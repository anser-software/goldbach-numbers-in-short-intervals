# Goldbach numbers in intervals of length log² x under RH

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24441477.svg)](https://doi.org/10.5281/zenodo.24441477)

**Claim (conditional on the Riemann hypothesis).** For every real x ≥ r = 4.0462…, where
r + log² r = 6, the interval (x, x + log² x] contains an even number that is a sum of two
primes. The starting point is sharp: for 4 ≤ x < r the interval contains none. On the whole
range x ≥ 4 the optimal constant is C\* = 2/log² 4 = 1.0406…. The best published constant was 123
(Chirre–Hagen, Res. Number Theory 2026). Hubbard has since announced 4.45 in an unrefereed
preprint (Hexagon 2610.00542), and version 0.5 of this work gave 2. He Li independently found the
first-moment refinement of the cover lemma that gives the constant 1, and posted it as
[issue #1](https://github.com/anser-software/goldbach-numbers-in-short-intervals/issues/1)
before v0.6 appeared.

> **Status: unreviewed preprint.** The work was done largely with an AI model (Claude, Anthropic).
> RH is assumed throughout; an announced formal proof of GRH has not been independently confirmed.

## Author
Anton Vynohradov. Licence: MIT for code, CC BY 4.0 for the paper (see `LICENSE`).

## Contents
- `paper/`: the paper (LaTeX and PDF).
- `scripts/rigorous_checks.py`: every numerical constant in the proof, checked in Arb ball
  arithmetic. Setup: `python3 -m venv .venv && .venv/bin/pip install -r requirements.txt`,
  then run `.venv/bin/python scripts/rigorous_checks.py`.
  The other scripts are floating-point cross-checks and are not used in the proof
  (`selberg_numeric.py` computes the values of J(10⁸, K) and A(10⁸, K) quoted in §9).
- `lean/`: a **conditional** Lean 4 / Mathlib formalization (build with `cd lean && lake build`).

## What the Lean formalization proves
The main result is `GoldbachRH.goldbach_log_sq_main` in `lean/GoldbachRH/Main.lean`:

    RiemannHypothesis → (RiemannHypothesis → SchoenfeldTheta) → ExplicitFormulaPsi →
      GoldbachVerifiedUpTo (4·10^18) → Prop13T →
      ∀ x ≥ 4, 6 ≤ x + log² x → ∃ n, IsGoldbachNumber n ∧ x < n ∧ n ≤ x + log² x

With the same hypotheses, `goldbach_Cstar_main` gives n ≤ x + (2/log² 4) log² x for every
x ≥ 4, and `goldbach_two_log_sq_main` recovers the v0.5 statement. Two companion theorems are
unconditional. `no_goldbach_below_cutoff` shows that (x, x + log² x] contains no Goldbach
number when 4 ≤ x and x + log² x < 6. `Cstar_optimal` shows that no constant below 2/log² 4
works at x = 4.

`Prop13T`, the 𝒯 row of Proposition 13, is itself derived from explicit hypotheses
(`GoldbachRH.Prop13.prop13T_of_cited` in `lean/GoldbachRH/Prop13Main.lean`):

    WeilR → Chandee → WeilEn → ZeroCount → NoLowZeros → SincLogMoments → L4 → L2 →
      SchoenfeldPsi → Prop13T

and `goldbach_log_sq_of_cited` is the main theorem with `Prop13T` replaced by these nine.

These theorems use only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`)
and contain no `sorry`. `RiemannHypothesis` and `riemannZeta` are Mathlib's definitions.

**Machine-checked:**
- the kernel facts that the cover argument uses (Lemma 4 (i) and (iv): W ≥ 0, monotonicity and (K1));
- Lemma 4 (ii): Ŵ ≥ 0, (2π)⁻¹∫Ŵ = 1 and (2π)⁻¹∫ξ²Ŵ = σ², via explicit closed forms and
  Mathlib's Fourier inversion theorem; and Lemma 4 (v), (K2);
- the first-moment cover (Lemma 6 with Corollary 5; `cover_lower_bound_fm` in `CoverFM*.lean`):
  the symmetric weight q(y) = min(w(y), w(x − y)), the structure of its level sets, the first
  moment of θ on each level from Schoenfeld's bound, the layer-cake integration over levels, the
  pair inequality and the reflection y ↦ x − y, the closed-form integral and the constant 9.55;
- Lemma 7 (the Schur bound ‖A‖²_ω ≤ x²𝒯), from the explicit formula, Fatou's lemma, a change
  of variables and Lemma 4 (ii);
- Lemma 8 (the term B);
- the ℰ row of Proposition 13 (prime powers), via Abel summation (Mathlib), Cauchy–Schwarz
  over exponents, and Bernoulli's inequality for the spacing of k-th powers. Its arithmetic input,
  Lemma 12 (L3), is Chebyshev's θ(t) ≤ t log 4, which Mathlib proves;
- the 𝒯 row of Proposition 13 from the hypotheses below (`Prop13*.lean`): the assembly from
  Lemmas 9–12 with all the constants of Table 1 and the exchange of the prime sum with the sum
  over zeros; Lemma 9 from `WeilR`, with the bound for the archimedean term from `Chandee` and
  the pole terms unconditionally; Lemma 10 from `WeilEn`; Lemma 11 (without RH) from `ZeroCount`,
  `NoLowZeros` and `SincLogMoments`; (L2) after partial summation against the kernel, with (K2);
  and the closed form of |c(t)|² with |c(t)|² ≤ δ²(1 + δ);
- the identity V_θ = A + B − P and the triangle-inequality step in (6);
- the complete range argument for all log x ≥ 42.8, with H = log² x. This follows a cruder but
  derivative-free route that is independent of the paper's;
- the range below 3.9·10¹⁸, from the verification hypothesis, and the cutoff r: the bound for
  x + log² x ≥ 6, its failure below, and the constant 2/log² 4 with its optimality at x = 4.

**Cited results, taken as hypotheses** (`lean/GoldbachRH/Zeros.lean`, `Defs.lean`, `Prop13*.lean`):
- `RiemannHypothesis`;
- `SchoenfeldTheta`: Schoenfeld's bound |θ(t) − t| < √t log² t/(8π) for t ≥ 599 under RH
  (Math. Comp. 30 (1976), Thm. 10, (6.3)). Only the cover uses it;
- `SchoenfeldPsi`: the same paper's bound |ψ(u) − u| ≤ √u log² u/(8π) for u ≥ 73.2 under RH
  (Thm. 10, (6.2)). Only the 𝒯 row uses it;
- `ExplicitFormulaPsi`: the explicit formula for ψ, with zeros counted with multiplicity.
  The statement has been checked numerically against the first 20 000 zeros;
- `GoldbachVerifiedUpTo (4·10^18)`: the computation of Oliveira e Silva, Herzog and Pardi;
- `Chandee`: Re ψ(z) ≤ log |z| for Re z ≥ 1/4, with ψ = Γ′/Γ (Chandee, Lemma 2.3);
- `NoLowZeros`: no nontrivial zero has |Im ρ| ≤ 14 (Platt);
- `ZeroCount`: |#{ρ : |Im ρ| ≤ T} − 2N₀(T)| ≤ 2(log T + 4) for T ≥ 14, with
  N₀(T) = (T/2π) log(T/2πe) + 7/8. This is a weakened two-sided form
  of Trudgian's bound for N(T) (Cor. 1). The passage from Trudgian's one-sided count to the
  two-sided one (the symmetry ρ ↦ ρ̄ and the absence of real zeros in the strip) is not
  formalized; `zeroCount_of_explicit` derives the statement from any two-sided bound of
  Trudgian's shape.

**Specialised explicit formulas, taken as hypotheses** (`Prop13LemmaR.lean`, `Prop13LemmaEn.lean`):
- `WeilR`: the Weil explicit formula for the test function h(r) = Ŵ(γ − r) of Lemma 9, and
  `WeilEn`: the Weil explicit formula for h(r) = |c(r)|² cos(r log n) of Lemma 10.

These are not the general formula (Rudnick–Sarnak, Prop. 2.1) but its specialisations, with the
pole values and the archimedean term already evaluated; in `WeilEn` the archimedean term is in
its real-variable form, valid because the test function vanishes near 0. Both were compared
numerically with the first 20 000 zeros. `WeilR` also presupposes, without proof, that
Ŵ(γ − r)Ω(r) is integrable in r (true by the decay in Lemma 4 (iii), which is not formalized);
otherwise Lean's integral is 0 and the statement would be false.

**The paper's own claims taken as hypotheses** (checked by computation in the paper, not in Lean):
- `L2`: under RH, Σ_{n≤t} Λ(n)²/n ≤ ½ log² t + 0.04 for t ≥ 1 (§7; an exact sieve to 10⁷ plus
  Schoenfeld's bound beyond);
- `L4`: Σ_γ γ⁻² ≤ 0.12 (§7; it follows from Trudgian's and Platt's results, so it could be derived
  from `ZeroCount` and `NoLowZeros`, but this is not done yet);
- `SincLogMoments`: (2/π)∫₀^∞ (sin s/s)²(c + log s)² ds = c² + 2a₁c + a₂ for all real c (§6,
  from the Mellin transform of (sin s/s)²).

Sums over zeros are taken in `[0, ∞]`, so a divergent sum is `∞` and cannot silently become `0`.

**Where the Lean proof of the 𝒯 row departs from the paper.** The statements of Lemmas 9–11 and
Proposition 13 are the paper's (Lemma 9 also asserts that its right side is nonnegative, and
Lemmas 10 and 11 assert absolute summability; all three are proved). Only some arguments differ,
and the paper's own arguments remain correct.
- Lemma 9: Jensen's inequality is replaced by the tangent line of log at γ² + σ² + 1/4, with
  the same result.
- Lemma 10: the archimedean term is bounded by 1.3425 ℓδ/√n (the paper has 1.4).
- Lemma 11, Step 2: the sum over zeros is truncated at height T, with the boundary term bounded
  by 50/T.
- Lemma 11, Step 4: on 14 ≤ t ≤ 1/ℓ the derivative of |c(t)|² is bounded via the opposite signs
  of its two parts, not via the Fourier representation |c(t)|² = ∫κ(u)e^{itu} du. This is weaker
  (2(1 + δ)δ²/t in place of (1 + δ)ℓ³), so the cubic coefficient of the error is about 1.35
  instead of the paper's 0.68 and the constant term uses about 117 instead of 115; both still lie
  inside the bracket 8/3 Λ³ + 33Λ² + 136Λ + 250 of Lemma 11.

The formalization of the 𝒯 row is due to Avinash Bhojanapalli
([PR #2](https://github.com/anser-software/goldbach-numbers-in-short-intervals/pull/2)).
