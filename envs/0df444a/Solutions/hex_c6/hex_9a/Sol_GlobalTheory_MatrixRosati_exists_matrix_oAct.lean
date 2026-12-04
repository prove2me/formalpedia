-- Prove2me | solution 1 for GlobalTheory.MatrixRosati.exists_matrix_oAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:58:07.598799+00:00
-- url     : https://prove2.me/submissions/b57a6840-d9d0-4f67-a925-6a58e70ca00d

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_49.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMatrixRingAct
import Definitions.hex_2e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RosatiAdjMul
import Definitions.hex_24.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RosatiAdjointOfBoxProjectionsStatement
import Definitions.hex_50.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMatrixOrderActionOnPower
import Theorems.hex_70.hex_72.Thm_GlobalTheory_MatrixRosati_rosatiAdj_prod
import Theorems.hex_f1.hex_3c.Thm_GlobalTheory_MatrixAction_act_sum
import Theorems.hex_4a.hex_4a.Thm_GlobalTheory_MatrixAction_act_zero
import Theorems.hex_18.hex_70.Thm_GlobalTheory_MatrixAction_exists_matrix_ringAct
import Theorems.hex_6f.hex_0f.Thm_GlobalTheory_T_rosati_adjoint_of_box_projections
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.MatrixRosati
namespace GlobalTheory.MatrixRosati
theorem _root_.solution : ∀ (S : Scheme.{0}) (P P' : PolAV S) (j : ℕ) (p : IsPowGrp P'.A P.A j) (w : LB.Iso P'.L (boxLB P.L p.pr)), w.IsGen → ∀ (L' : RigLB P'.A), L'.L = P'.L → Nonempty (CubicalStr P'.A L') → ∀ (O : Type) [Ring O] [StarRing O] (ιA : P.OAct O), ∃ ι' : P'.OAct (Matrix (Fin j) (Fin j) O), (∀ (m : (Matrix (Fin j) (Fin j) O)) (i : Fin j), ι'.act m ≫ p.pr i = ∏ l, p.pr l ≫ ιA.act (m i l)) := by
  intro S P P' j p w hw L' hL' ⟨c⟩ O _ _ ιA
  obtain ⟨ρ, hρ⟩ := GlobalTheory.MatrixAction.exists_matrix_ringAct S P.A P'.A j p O ιA.toRingAct
  have hs : ∀ (i l : Fin j) (a : O) (s : Fin j), ρ.act (Matrix.single i l a) ≫ p.pr s
      = if s = i then p.pr l ≫ ιA.act a else 1 := by
    intro i l a s
    rw [hρ]
    split_ifs with h
    · subst h
      rw [Finset.prod_eq_single l]
      · rw [Matrix.single_apply_same]
      · intro t _ ht
        rw [Matrix.single_apply_of_col_ne _ _ ht.symm, GlobalTheory.MatrixAction.act_zero, MonObj.comp_one]
      · intro h
        exact absurd (Finset.mem_univ l) h
    · refine Finset.prod_eq_one fun t _ => ?_
      rw [Matrix.single_apply_of_row_ne (Ne.symm h), GlobalTheory.MatrixAction.act_zero, MonObj.comp_one]
  refine ⟨⟨ρ, fun m => ?_⟩, hρ⟩
  have e1 : m = ∑ k : Fin j × Fin j, Matrix.single k.1 k.2 (m k.1 k.2) := by
    rw [Fintype.sum_prod_type]
    exact Matrix.matrix_eq_sum_single m
  have e2 : star m = ∑ k : Fin j × Fin j, Matrix.single k.2 k.1 (star (m k.1 k.2)) := by
    rw [Fintype.sum_prod_type_right]
    exact Matrix.matrix_eq_sum_single (star m)
  rw [e2]
  conv => enter [3, 2]; rw [e1]
  rw [GlobalTheory.MatrixAction.act_sum, GlobalTheory.MatrixAction.act_sum, ← hL']
  refine rosatiAdj_prod P'.A L' c _ _ _ fun k _ => ?_
  rw [hL']
  exact GlobalTheory.T.rosati_adjoint_of_box_projections S P.A P'.A j p P.L P'.L P.isLB P'.isLB w hw _ _ _ _ k.1 k.2
    (hs _ _ _) (hs _ _ _) (ιA.rosati _)
end GlobalTheory.MatrixRosati
