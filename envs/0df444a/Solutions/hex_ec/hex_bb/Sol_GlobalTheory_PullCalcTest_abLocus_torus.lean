-- Prove2me | solution 1 for GlobalTheory.PullCalcTest.abLocus_torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:17:35.067308+00:00
-- url     : https://prove2.me/submissions/3beaebec-1d6b-4e6f-9847-8682d91fb5a2

import Mathlib
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_d3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRankOneNonproperPowerSeries
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_25.hex_a2.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotIsProjOverAffineLine
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_f9.hex_3a.Thm_GlobalTheory_MultiplicativeTorusSetting_not_isProper_torus
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_TorusCube_HasVal_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_bf.hex_27.Thm_GlobalTheory_ZJ_Core_Test_isSemiAbelian


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PullCalcTest
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.PullCalcTest
theorem _root_.solution (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    IsSemiAbelian (splitTorus (Spec (CommRingCat.of k)) ℤ) ∧ abLocus (splitTorus (Spec (CommRingCat.of k)) ℤ) = ∅ := by
  refine ⟨GlobalTheory.Diag.isSemiAbelian _ ℤ, Set.eq_empty_of_forall_notMem fun s hs => ?_⟩
  have h := hs k (𝟙 _) ⟨s, rfl⟩
  refine GlobalTheory.MultiplicativeTorusSetting.not_isProper_torus (k := k) ?_
  have e : (splitTorus (Spec (CommRingCat.of k)) ℤ).hom =
      inv (pullback.fst (splitTorus (Spec (CommRingCat.of k)) ℤ).hom (𝟙 _)) ≫ pullback.snd _ (𝟙 _) := by
    rw [IsIso.eq_inv_comp, pullback.condition, Category.comp_id]
  rw [e]
  infer_instance
end GlobalTheory.PullCalcTest
