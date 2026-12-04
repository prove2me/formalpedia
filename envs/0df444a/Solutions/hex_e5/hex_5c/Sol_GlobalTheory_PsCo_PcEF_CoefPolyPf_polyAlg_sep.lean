-- Prove2me | solution 1 for GlobalTheory.PsCo.PcEF.CoefPolyPf.polyAlg_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:58:22.826342+00:00
-- url     : https://prove2.me/submissions/a7da70b7-0eb2-4a19-98c9-02f4ad67e8f9

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_a0.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvConjTransposeMem
import Theorems.hex_84.hex_f3.Thm_GlobalTheory_PsCo_PcEF_CoefPolyPf_toMK_injective
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Pointwise Matrix
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1 (Mat Poly ev)
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.CoefPolyPf
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.PsCo.PcEF.CoefPolyPf
theorem _root_.solution : (polyAlg ε).SeparatesPoints := by
  intro x y hxy
  have hne : toMK x ≠ toMK y := fun h => hxy (toMK_injective h)
  obtain ⟨a, b, hab⟩ : ∃ a b, toMK x a b ≠ toMK y a b := by
    by_contra hc
    push_neg at hc
    exact hne (Matrix.ext hc)
  exact ⟨_, ⟨coordC (a, b), StarAlgebra.subset_adjoin ℂ _ ⟨(a, b), rfl⟩, rfl⟩, hab⟩
end GlobalTheory.PsCo.PcEF.CoefPolyPf
