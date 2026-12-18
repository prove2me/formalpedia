-- Prove2me | Theorems.hex_47.hex_79.Thm_HotellingEq_theorem_9
-- name    : HotellingEq.theorem_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:42.137176+00:00
-- url     : https://prove2.me/theorems/47791ba2-6cb1-5d38-8a62-d413a3a3de69
-- title:
--   Theorem 9 — with co-location, a 4ϵ-equilibrium in time poly(m, R, M/ϵ)
-- statement:
--   In the model with continuous voters (density f ≤ M, total mass 1, oracles F and Cut) and candidates, with several candidates per location allowed: for every ϵ > 0, if an ϵ-equilibrium exists then the algorithm of Theorem 9 outputs a 4ϵ-equilibrium Ψ of m candidates on [0, R], at a cost of at most C·((m + 1)(R + 1)(M/ϵ + 1))^k for universal C, k.
--
--   Differences from the source:
--   - encoding: voter density f : [0, R] → R+ ∪ {0}, f ≤ M, ∫_0^R f = 1; oracle F(z) = ∫_0^z f → DensityInstance (measurable f ≥ 0, f ≤ M on [0, R], ∫⁻ over [0, R] equal to 1); μ = f·Lebesgue on [0, R]; cdf z = μ[0, z]; reason: same instances
--   - reading: Appendix D.5: Section 4 model with co-location allowed → DensityInstance with D.1 profiles on Pc = [0, R], no δ-separation; reason: "remove this restriction in the appendix" (PDF 15)
--   - encoding: Ψ = (S, λ): sorted distinct locations with multiplicities λi > 0, Σλi = m; Ψ + s, Ψ − s → a finitely supported c : ℝ →₀ ℕ (support S, c(si) = λi); Ψ + s = c + single s 1, Ψ − s = c − single s 1; reason: exactly the two cases of each definition on PDF 31
--   - reading: "computed in time poly(m, R, M/ϵ)" in the unit-cost real model with oracles F(z), Cut(z, v) → the explicit program (Counted model; each query costs 1) with cost ≤ C·((m + 1)(R + 1)(M/ϵ + 1))^k for universal C, k; reason: the paper's model (PDF 15); poly read as a uniform polynomial bound
--   - reading: Cut(z, v) for z ∈ [0, R], v ∈ [0, R], returning y ≥ z with F(y) − F(z) = v, or 1, "arbitrarily but consistently" → every function satisfying CutSpec (z ∈ [0, R], v ∈ [0, 1]) is allowed; reason: v is a mass of a probability measure, so its range is [0, 1]; "arbitrary but consistent" = any fixed function with the specification
--   - reading: α = ϵ/(4M), "we assume 1/α is an integer", Pα = {0, α, …, R} → the program finds the least N ≥ 1 with N·ϵ ≥ 4MR by counting and uses α = R/N ≤ ϵ/(4M), Pα = {0, α, …, R}; reason: these are properties the algorithm arranges, not hypotheses on the instance (R is not assumed integral)
--   - reading: the binary search for an unknown ϵ (PDF 16) → ϵ is an input; reason: Theorem 7 is stated for a given ϵ > 0
--   - encoding: m candidates → 1 ≤ m; reason: an instance has at least one candidate; the table is indexed by i ∈ [m]
--   - reading: "ϵ-eqilibrium", "can be computer" → ϵ-equilibrium, computed; reason: typos
--   - reading: the algorithm of D.5 (PDF 37-38) → the D.2.1 table with the D.5 conditions (slack 2ϵ; base case by analogy) on Pα, the profile read off from a start cell with value 1, the quantile profile otherwise; reason: "We will use the same approach as in Section 4"; the base case of D.5 is not printed
-- source:
--   arXiv:2412.12523v2, Theorem 9, p. 37

import Definitions.hex_ae.hex_a3.Def_HotellingEq_approxSec4Multi

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Theorem 9 (PDF p. 37): with continuous voters and candidates and co-location allowed, if an `ϵ`-equilibrium exists (`ϵ > 0`), the algorithm computes a `4ϵ`-equilibrium in time `poly(m, R, M/ϵ)`. -/
theorem theorem_9 : ∃ C : ℝ, ∃ k : ℕ,
    ∀ (I : DensityInstance) (m : ℕ), 1 ≤ m → ∀ Cut : ℝ → ℝ → ℝ, I.CutSpec Cut → ∀ ε : ℝ, 0 < ε →
      ((approxSec4Multi I.R I.M ε m I.cdf Cut).cost : ℝ) ≤
          C * (((m : ℝ) + 1) * (I.R + 1) * (I.M / ε + 1)) ^ k ∧
      ((∃ c : ℝ →₀ ℕ, IsMProfile (Set.Icc 0 I.R) m c ∧ IsMEpsEq I.μ (Set.Icc 0 I.R) ε c) →
        IsMProfile (Set.Icc 0 I.R) m (approxSec4Multi I.R I.M ε m I.cdf Cut).val ∧
        IsMEpsEq I.μ (Set.Icc 0 I.R) (4 * ε) (approxSec4Multi I.R I.M ε m I.cdf Cut).val) := by sorry

end HotellingEq
