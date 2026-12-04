-- Prove2me | solution 1 for RootFieldNumerics.FlImm.eq_zero_of_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:18:07.179365+00:00
-- url     : https://prove2.me/submissions/4f59e151-9ae7-4ce2-be43-921f44c1a941

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_3c.hex_a3.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVec
import Definitions.hex_62.hex_95.Def_Development_WeilBound_CoreStatements_FlagImmersions_EqZeroOfTri
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics
open Filter Topology Matrix
open RootFieldNumerics.FlImm
variable {N e : ℕ}
namespace RootFieldNumerics.FlImm
theorem _root_.solution {L W : Matrix (Fin N) (Fin N) ℂ} (hd : IsUnit L.det) (hL : ∀ a b, a < b → L a b = 0)
    (hW : W.BlockTriangular id) (h : ∀ a b, a ≤ b → (L * W) a b = 0) : W = 0 := by
  letI := L.invertibleOfIsUnitDet hd
  have hL' : L.BlockTriangular OrderDual.toDual := fun a b hab => hL a b hab
  have hI := Matrix.blockTriangular_inv_of_blockTriangular hL'
  ext a b
  rcases lt_or_ge b a with hab | hab
  · exact hW hab
  · have e1 : W = L⁻¹ * (L * W) := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul]
    rw [e1, Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    rcases le_or_gt c b with hc | hc
    · rw [h c b hc, mul_zero]
    · have hac : a < c := lt_of_le_of_lt hab hc
      rw [hI (OrderDual.toDual_lt_toDual.2 hac), zero_mul]
end RootFieldNumerics.FlImm
