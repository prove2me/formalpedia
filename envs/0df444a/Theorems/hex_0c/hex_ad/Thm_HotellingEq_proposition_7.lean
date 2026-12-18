-- Prove2me | Theorems.hex_0c.hex_ad.Thm_HotellingEq_proposition_7
-- name    : HotellingEq.proposition_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:04.828098+00:00
-- url     : https://prove2.me/theorems/0cad52bd-3ee7-5bc5-86b7-08c26c8007e6
-- title:
--   Proposition 7 — characterization of ϵ-equilibria with co-location
-- statement:
--   In the Section 4 model with co-location allowed, Ψ = (S, λ) on [0, R] is an ϵ-equilibrium iff (i) no candidate at s_i gains more than ϵ by moving to any s′ ∈ [s_{i−1}, s_{i+1}] ∩ [0, R], and (ii) every candidate's utility is at least u_new(s′, Ψ) − ϵ for every s′ ∈ [0, R].
--
--   Differences from the source:
--   - encoding: voter density f : [0, R] → R+ ∪ {0}, f ≤ M, ∫_0^R f = 1; oracle F(z) = ∫_0^z f → DensityInstance (measurable f ≥ 0, f ≤ M on [0, R], ∫⁻ over [0, R] equal to 1); μ = f·Lebesgue on [0, R]; cdf z = μ[0, z]; reason: same instances
--   - reading: Appendix D.5: Section 4 model with co-location allowed → DensityInstance with D.1 profiles on Pc = [0, R], no δ-separation; reason: "remove this restriction in the appendix" (PDF 15)
--   - encoding: Ψ = (S, λ): sorted distinct locations with multiplicities λi > 0, Σλi = m; Ψ + s, Ψ − s → a finitely supported c : ℝ →₀ ℕ (support S, c(si) = λi); Ψ + s = c + single s 1, Ψ − s = c − single s 1; reason: exactly the two cases of each definition on PDF 31
--   - encoding: dummy candidates s0 = −∞, s_{m+1} = +∞ (B(±∞, Pv) = B2(±∞, Pv) = ∅) → ⊥ : WithBot ℝ and ⊤ : WithTop ℝ; on a dummy side the region is unbounded and no atom is split; reflection sets of a dummy are empty; reason: ℝ has no ±∞; same utilities
--   - reading: max over Pc ∩ [s_{i−1}, s_{i+1}] and over Pc = [0, R] → ∀-forms (sup bounds); reason: a newcomer's utility need not attain its supremum on [0, R]; the ∀-form is equivalent to the sup-form
-- source:
--   arXiv:2412.12523v2, Proposition 7, p. 38

import Definitions.hex_33.hex_68.Def_HotellingEq_approxSec4
import Definitions.hex_40.hex_6b.Def_HotellingEq_utilMulti

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Proposition 7 (PDF p. 38): `Ψ` is an `ϵ`-equilibrium (continuous voters and candidates, co-location allowed) iff (i) and (ii) of Proposition 5 hold with slack `ϵ`; the maxima over `[0, R]` are read as suprema (`∀`-forms). -/
theorem proposition_7 (I : DensityInstance) (ε : ℝ) (c : ℝ →₀ ℕ)
    (hc : (↑c.support : Set ℝ) ⊆ Set.Icc 0 I.R) :
    IsMEpsEq I.μ (Set.Icc 0 I.R) ε c ↔
      ((∀ x ∈ c.support, ∀ s ∈ Set.Icc 0 I.R, leftNbr c.support x ≤ (s : WithBot ℝ) →
          (s : WithTop ℝ) ≤ rightNbr c.support x →
          unewM I.μ (remCand c x) s - ε ≤ utilMulti I.μ c x) ∧
        (∀ x ∈ c.support, ∀ s ∈ Set.Icc 0 I.R, unewM I.μ c s - ε ≤ utilMulti I.μ c x)) := by sorry

end HotellingEq
