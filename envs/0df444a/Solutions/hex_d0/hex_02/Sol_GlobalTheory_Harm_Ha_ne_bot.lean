-- Prove2me | solution 1 for GlobalTheory.Harm.Ha_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:17:24.709304+00:00
-- url     : https://prove2.me/submissions/e66376f7-64a3-48e1-874d-eb5dee0b26c6

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_9a.hex_5d.Thm_GlobalTheory_Harm_span_Ha
import Theorems.hex_ca.hex_9e.Thm_GlobalTheory_Harm_rowHighest_ne_bot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix NumberField
open ReciprocityTheory.ChartRestriction.G.FD (cc herm)
open GlobalTheory GlobalTheory.Harm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {K : Type*} [Field K]
  {T : Type*} {p q n : ℕ}
variable (τ : T → E →+* K) {c : T → Fin p → ℕ} {c' : T → Fin q → ℕ}
  {Λ Λ' : Submodule (𝓞 E) (Fin n → E)} {P : Poly K T p q (Fin n)}
variable [NumberField K]
variable [Fintype T]
variable (c c')
namespace GlobalTheory.Harm
theorem _root_.solution (h : p + q ≤ n) (hΛ : Submodule.span E (Λ : Set (Fin n → E)) = ⊤) :
    Ha τ c c' Λ ≠ ⊥ := fun e =>
  rowHighest_ne_bot (R := K) h c c' (by rw [← span_Ha τ c c' hΛ, e]; simp)
end GlobalTheory.Harm
