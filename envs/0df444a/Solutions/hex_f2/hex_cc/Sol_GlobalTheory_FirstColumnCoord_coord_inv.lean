-- Prove2me | solution 1 for GlobalTheory.FirstColumnCoord.coord_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:11:38.367781+00:00
-- url     : https://prove2.me/submissions/a6b71586-d4b1-4c91-b644-57e987bbca4f

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_a3.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingCons
import Definitions.hex_b2.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralPiProdTwo
import Definitions.hex_a6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoordinatesInverseFirstColumnInfiniteGL
import Theorems.hex_1f.hex_10.Thm_GlobalTheory_FirstColumnCoord_firstColumnBlockMatrix_apply_zero_zero
import Theorems.hex_c2.hex_58.Thm_GlobalTheory_FirstColumnCoord_blk_zs
import Theorems.hex_87.hex_3f.Thm_GlobalTheory_FirstColumnCoord_blk_sz
import Theorems.hex_04.hex_06.Thm_GlobalTheory_FirstColumnCoord_blk_ss
import Theorems.hex_48.hex_6c.Thm_GlobalTheory_FirstColumnCoord_blk_col
import Theorems.hex_3f.hex_c3.Thm_GlobalTheory_FirstColumnCoord_det_blk
import Theorems.hex_43.hex_a9.Thm_GlobalTheory_FirstColumnCoord_mul_inv_col
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fb.hex_fc.Thm_GlobalTheory_GLFirstColumn_det_blk
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


attribute [local simp] GlobalTheory.FirstColumnCoord.firstColumnBlockMatrix_apply_zero_zero
attribute [local simp] GlobalTheory.FirstColumnCoord.blk_zs
attribute [local simp] GlobalTheory.FirstColumnCoord.blk_sz
attribute [local simp] GlobalTheory.FirstColumnCoord.blk_ss

set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.OrbitTerm
noncomputable section
open GlobalTheory GlobalTheory.FirstColumnCoord
variable {k : ℕ}
variable (s : (Fin (k + 1) → ℂ) → Fin (k + 1) → Fin (k + 1) → ℂ)
variable {s} (hs : ∀ x, x ≠ 0 → (Matrix.of (s x)).det = 1 ∧ ∀ a, s x a 0 = x a)
include hs
namespace GlobalTheory.FirstColumnCoord
theorem _root_.solution (x : Fin (k + 1) → ℂ) (hx : x ≠ 0) (h : Matrix (Fin k) (Fin k) ℂ) (hh : h.det ≠ 0)
    (T : Fin k → ℂ) :
    xc (blk h (T ᵥ* h) * (Matrix.of (s x))⁻¹) = x ∧ hL s (blk h (T ᵥ* h) * (Matrix.of (s x))⁻¹) = h ∧
      TL s (blk h (T ᵥ* h) * (Matrix.of (s x))⁻¹) = T := by
  have hu : IsUnit (Matrix.of (s x)).det := by rw [(hs x hx).1]; exact isUnit_one
  have h1 : xc (blk h (T ᵥ* h) * (Matrix.of (s x))⁻¹) = x := by
    funext a
    simp only [xc]
    rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hu,
      mul_inv_col _ _ (by rwa [det_blk]) (blk_col _ _)]
    exact (hs x hx).2 a
  have h2 : mm s (blk h (T ᵥ* h) * (Matrix.of (s x))⁻¹) = blk h (T ᵥ* h) := by
    rw [mm, h1, Matrix.nonsing_inv_mul_cancel_right _ _ hu]
  have h3 : hL s (blk h (T ᵥ* h) * (Matrix.of (s x))⁻¹) = h := by
    ext a b; rw [hL, h2]; simp
  refine ⟨h1, h3, ?_⟩
  rw [TL, h3, h2]
  simp only [blk_zs]
  show (T ᵥ* h) ᵥ* _ = _
  rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hh.isUnit, Matrix.vecMul_one]
end GlobalTheory.FirstColumnCoord
