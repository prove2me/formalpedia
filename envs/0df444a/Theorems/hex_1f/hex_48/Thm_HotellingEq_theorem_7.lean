-- Prove2me | Theorems.hex_1f.hex_48.Thm_HotellingEq_theorem_7
-- name    : HotellingEq.theorem_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:24.630428+00:00
-- url     : https://prove2.me/theorems/1f484b57-bc08-51b0-ae85-bae295624bb9
-- title:
--   Theorem 7 — a 4ϵ-equilibrium in time poly(m, R, M/ϵ)
-- statement:
--   In the model with continuous voters (density f ≤ M of total mass 1 on [0, R], oracles F and Cut) and continuous candidates, for every ϵ > 0 and all sufficiently small δ: if an ϵ-equilibrium exists then the algorithm of Theorem 7 outputs a 4ϵ-equilibrium (m distinct δ-separated points of [0, R]); its cost is at most C·((m + 1)(R + 1)(M/ϵ + 1))^k for universal C, k.
--
--   Differences from the source:
--   - encoding: voter density f : [0, R] → R+ ∪ {0}, f ≤ M, ∫_0^R f = 1; oracle F(z) = ∫_0^z f → DensityInstance (measurable f ≥ 0, f ≤ M on [0, R], ∫⁻ over [0, R] equal to 1); μ = f·Lebesgue on [0, R]; cdf z = μ[0, z]; reason: same instances
--   - reading: δ "approaching zero, smaller than any of the other parameters", Mδ < 10⁻³ (PDF 5, 15) → ∃ δ₀(m, M, R, ϵ) > 0 with M·δ₀ < 10⁻³ such that the claim holds for every δ ∈ (0, δ₀]; reason: the paper never fixes δ; "for all sufficiently small δ" is the reading of "approaching zero"
--   - reading: ϵ-equilibrium (PDF 5): deviations s′i ∈ [0, 1] → deviations s′ ∈ [0, R] with |s′ − sj| ≥ δ for j ≠ i; reason: typo: the candidate space of Section 4 is Pc = [0, R]
--   - reading: "computed in time poly(m, R, M/ϵ)" in the unit-cost real model with oracles F(z), Cut(z, v) → the explicit program (Counted model; each query costs 1) with cost ≤ C·((m + 1)(R + 1)(M/ϵ + 1))^k for universal C, k; reason: the paper's model (PDF 15); poly read as a uniform polynomial bound
--   - reading: Cut(z, v) for z ∈ [0, R], v ∈ [0, R], returning y ≥ z with F(y) − F(z) = v, or 1, "arbitrarily but consistently" → every function satisfying CutSpec (z ∈ [0, R], v ∈ [0, 1]) is allowed; reason: v is a mass of a probability measure, so its range is [0, 1]; "arbitrary but consistent" = any fixed function with the specification
--   - reading: α = ϵ/(4M), "we assume 1/α is an integer", Pα = {0, α, …, R} → the program finds the least N ≥ 1 with N·ϵ ≥ 4MR by counting and uses α = R/N ≤ ϵ/(4M), Pα = {0, α, …, R}; reason: these are properties the algorithm arranges, not hypotheses on the instance (R is not assumed integral)
--   - reading: "use the dynamic program from Theorem 2 to obtain a 2ϵ-equilibrium Ŝ" (PDF 16) → the program fills the C1′/C2′ table with slack 2ϵ on Pα, follows the table from a start cell with value 1 to output a profile, and outputs the quantile profile if no start cell has value 1; reason: "decides and finds" (PDF 19): the profile is read off the table; the fallback is never used when an ϵ-equilibrium exists
--   - reading: the binary search for an unknown ϵ (PDF 16) → ϵ is an input; reason: Theorem 7 is stated for a given ϵ > 0
--   - encoding: m candidates → 1 ≤ m; reason: an instance has at least one candidate; the table is indexed by i ∈ [m]
--   - encoding: strategy profile S = (s1, …, sm) of distinct positions, s1 < ⋯ < sm → a Finset ℝ of card m inside Pc (IsProfile); a candidate is identified with her position and s_{i−1}, s_{i+1} are leftNbr S s, rightNbr S s; reason: candidates are interchangeable and positions distinct; the utility depends only on the positions
-- source:
--   arXiv:2412.12523v2, Theorem 7, p. 15

import Definitions.hex_33.hex_68.Def_HotellingEq_approxSec4

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Theorem 7 (PDF p. 15): with continuous voters (density `f ≤ M`, oracles `F` and `Cut`), if an `ϵ`-equilibrium exists (`ϵ > 0`), the algorithm computes a `4ϵ`-equilibrium in time `poly(m, R, M/ϵ)`. -/
theorem theorem_7 : ∃ C : ℝ, ∃ k : ℕ, ∃ δ₀ : ℕ → ℝ → ℝ → ℝ → ℝ,
    (∀ m M R ε, 0 < δ₀ m M R ε ∧ M * δ₀ m M R ε < 1 / 1000) ∧
    ∀ (I : DensityInstance) (m : ℕ), 1 ≤ m → ∀ Cut : ℝ → ℝ → ℝ, I.CutSpec Cut → ∀ ε : ℝ, 0 < ε →
      ((approxSec4 I.R I.M ε m I.cdf Cut).cost : ℝ) ≤
          C * (((m : ℝ) + 1) * (I.R + 1) * (I.M / ε + 1)) ^ k ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ m I.M I.R ε →
        (∃ S : Finset ℝ, IsProfile (Set.Icc 0 I.R) m S ∧ IsSeparated δ S ∧
          IsEpsEq I.μ (Set.Icc 0 I.R) δ ε S) →
        IsProfile (Set.Icc 0 I.R) m (approxSec4 I.R I.M ε m I.cdf Cut).val.toFinset ∧
        IsSeparated δ (approxSec4 I.R I.M ε m I.cdf Cut).val.toFinset ∧
        IsEpsEq I.μ (Set.Icc 0 I.R) δ (4 * ε) (approxSec4 I.R I.M ε m I.cdf Cut).val.toFinset := by sorry

end HotellingEq
