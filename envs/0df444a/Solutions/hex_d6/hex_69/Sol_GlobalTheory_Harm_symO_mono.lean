-- Prove2me | solution 1 for GlobalTheory.Harm.symO_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:26:30.540902+00:00
-- url     : https://prove2.me/submissions/33dbac54-f27f-490c-bbdc-ec9d737564fc

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_8c.hex_03.Thm_GlobalTheory_Harm_xForm_mem_symO
import Theorems.hex_fc.hex_5f.Thm_GlobalTheory_Harm_yForm_mem_symO
import Theorems.hex_e8.hex_c1.Thm_GlobalTheory_Harm_symO_le_iff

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
namespace GlobalTheory.Harm
theorem _root_.solution (h : Λ ≤ Λ') : symO p q τ Λ ≤ symO p q τ Λ' :=
  (symO_le_iff τ).2 ⟨fun t a _ hv => xForm_mem_symO τ t a (h hv),
    fun t b _ hv => yForm_mem_symO τ t b (h hv)⟩
end GlobalTheory.Harm
