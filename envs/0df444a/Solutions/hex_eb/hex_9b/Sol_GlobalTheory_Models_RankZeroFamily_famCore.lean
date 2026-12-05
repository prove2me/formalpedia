-- Prove2me | solution 1 for GlobalTheory.Models.RankZeroFamily.famCore
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:05:21.01937+00:00
-- url     : https://prove2.me/submissions/8775182d-5a30-4ee7-8cc0-728385a0f67b

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_2c.hex_13.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsGeometricPoint
import Definitions.hex_b1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverOfIsIso
import Definitions.hex_88.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoOfNoTwoTorsion
import Theorems.hex_df.hex_8f.Thm_GlobalTheory_Models_RankZeroFamily_fullObj_zero
import Theorems.hex_c3.hex_f7.Thm_GlobalTheory_Models_RankZeroFamily_isIso_fullObj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.RankZeroFamily
open RankZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {n N : ℕ}
theorem solution (hD : D.p + D.q = 0) (n N : ℕ) :
    FamCore D (𝟙 (Sp (RZ H n N))) (Inhab.zeroTriple H _) (fun _ => 1) := by
  refine ⟨inferInstance, inferInstance, isQProjOver_of_isIso _ inferInstance, inferInstance, fullObj_zero hD _,
    fun S s t lv hr _ hf o => ?_, fun k _ x _ _ _ _ e _ _ => by simpa using e⟩
  have hz := isIso_zeroTriple (H := H) (Sp (RZ H n N))
  obtain ⟨ν⟩ := nonempty_sabMap (isIso_fullObj hD o) hz s
  exact ⟨s, ⟨Category.comp_id _, ν, fun _ => sec_comm hz ν.cart.1.w _ _⟩,
    fun f hf => (Category.comp_id f).symm.trans hf.1⟩
