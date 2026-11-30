-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.plane_le_of_tgt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:45:32.637356+00:00
-- url     : https://prove2.me/submissions/9075712f-6ab3-4428-bc39-c51a82bdc8e6

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Theorems.hex_57.hex_81.Thm_Formalism_MainNotions_Pf14_mem_colSpan
import Theorems.hex_b8.hex_13.Thm_Formalism_MainNotions_Pf14_mulVec_cancel
import Theorems.hex_00.hex_2a.Thm_Formalism_MainNotions_Pf14_mem_plane
import Theorems.hex_fa.hex_cd.Thm_Formalism_MainNotions_Pf14_col_eq
import Theorems.hex_3a.hex_f9.Thm_Formalism_MainNotions_Pf14_cc_p
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G
variable {p n' : ℕ} [Fact p.Prime] {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}
namespace Formalism.MainNotions.Pf14
theorem _root_.solution [IsDomain W] [IsFractionRing W Qq] (φ : WF p n' ≃+* W) (r : ℕ) (hpQ : (p : Qq) ≠ 0)
    (g g' : Matrix (Fin k) (Fin k) (WF p n'))
    (h : Matrix (Fin k) (Fin k) Qq) (hh : IsUnit h.det)
    (hle : colSpan W (h * (Ng φ g).map (algebraMap W Qq) * dD Qq p r k) ≤
      colSpan W (h * (Ng φ g').map (algebraMap W Qq) * dD Qq p r k)) :
    ratPlane p n' r g ≤ ratPlane p n' r g' := by
  have hinj : Function.Injective (algebraMap W Qq) := IsFractionRing.injective W Qq
  have hcol : ∀ c : Fin k, ∃ y : Fin k → W,
      (fun i => (h * (Ng φ g).map (algebraMap W Qq) * dD Qq p r k) i c) =
        (h * (Ng φ g').map (algebraMap W Qq) * dD Qq p r k).mulVec (fun b => algebraMap W Qq (y b)) := by
    intro c
    have hc : (fun i => (h * (Ng φ g).map (algebraMap W Qq) * dD Qq p r k) i c) ∈
        colSpan W (h * (Ng φ g).map (algebraMap W Qq) * dD Qq p r k) := by
      unfold colSpan
      exact Submodule.subset_span ⟨c, rfl⟩
    exact (mem_colSpan _ _).mp (hle hc)
  choose Y hY using hcol
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨c, hc, rfl⟩
  rw [SetLike.mem_coe, mem_plane]
  refine ⟨fun i => WittVector.constantCoeff (φ.symm (Y c i)), ?_⟩
  have h1 := hY c
  rw [Matrix.mul_assoc h, Matrix.mul_assoc h, col_eq, ← Matrix.mulVec_mulVec] at h1
  have h2 := mulVec_cancel h hh h1
  funext j
  have h3 := congrFun h2 j
  simp only [dD, Matrix.mul_diagonal, Matrix.map_apply, Ng, Matrix.mulVec, dotProduct, if_pos hc] at h3
  have h5 : algebraMap W Qq (φ (g⁻¹ c j)) = (∑ i, algebraMap W Qq (φ (g'⁻¹ i j)) *
      (if i.val < r then ((p : Qq))⁻¹ else 1) * algebraMap W Qq (Y c i)) * (p : Qq) := by
    rw [← h3, mul_assoc, inv_mul_cancel₀ hpQ, mul_one]
  have h4 : algebraMap W Qq (φ (g⁻¹ c j)) = algebraMap W Qq
      (∑ i, φ (g'⁻¹ i j) * (if i.val < r then 1 else (p : W)) * Y c i) := by
    rw [h5, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : i.val < r
    · simp only [hi, if_true, map_mul, map_one, mul_one]
      rw [mul_assoc, mul_assoc, mul_left_comm ((p : Qq))⁻¹, inv_mul_cancel₀ hpQ, mul_one]
    · simp only [hi, if_false, map_mul, map_natCast, mul_one]
      ring
  have h6 := hinj h4
  have h7 : g⁻¹ c j = ∑ i, g'⁻¹ i j * (if i.val < r then 1 else (p : WF p n')) * φ.symm (Y c i) := by
    rw [← φ.symm_apply_apply (g⁻¹ c j), h6, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : i.val < r <;> simp [hi]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_apply, Pi.zero_apply]
  rw [h7, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : i.val < r
  · rw [if_pos hi, if_pos hi, mul_one, map_mul, mul_comm]
  · rw [if_neg hi, if_neg hi, mul_zero, map_mul, map_mul, cc_p, mul_zero, zero_mul]
end Formalism.MainNotions.Pf14
