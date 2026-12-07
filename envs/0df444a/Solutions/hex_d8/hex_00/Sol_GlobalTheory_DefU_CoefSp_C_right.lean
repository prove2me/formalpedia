-- Prove2me | solution 1 for GlobalTheory.DefU.CoefSp.C_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:15:09.772082+00:00
-- url     : https://prove2.me/submissions/5626c167-b05f-4380-aaa4-4e8655b8eed6

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_01.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryAdmissibleFiniteMultiplicity
import Definitions.hex_f2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueWeightDefiniteUnitaryAt
import Definitions.hex_2e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitePartAtOwnWeightNeBot
import Definitions.hex_a5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimensionalArchRestrictionSpaceOfWei
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.DefU GlobalTheory.DefU.CoefSp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.DefU.CoefSp
theorem _root_.solution (W : GlobalTheory.DefU.Wt E n) {c : infU E n → ℂ} (hc : c ∈ C W) (y : infU E n) :
    (fun x => c (x * y)) ∈ C W := by
  obtain ⟨B, rfl⟩ := hc
  refine ⟨B ∘ₗ LinearMap.mulRight ℂ (W.rep y), funext fun x => ?_⟩
  change B (W.rep x * W.rep y) = B (W.rep (x * y))
  exact congrArg B (map_mul W.rep x y).symm
end GlobalTheory.DefU.CoefSp
