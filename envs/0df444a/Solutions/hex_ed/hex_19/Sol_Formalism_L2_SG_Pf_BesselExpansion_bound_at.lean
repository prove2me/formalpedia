-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BesselExpansion.bound_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:40:11.231135+00:00
-- url     : https://prove2.me/submissions/33a01948-61c1-4d84-b773-e8f474130f15

import Definitions.hex_06.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedUniformRotatedOfExpansion
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Definitions.hex_ed.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselExpansion
import Theorems.hex_ae.hex_3c.Thm_Formalism_L2_SG_Pf_BesselExpansion_max_one_div_mul_le
import Theorems.hex_d0.hex_20.Thm_Formalism_L2_SG_Pf_BesselExpansion_frame_bounds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c7.hex_1d.Thm_Formalism_MainNotions_BesselShellMomentBounds_GPoint_loc
import Theorems.hex_cd.hex_42.Thm_Formalism_MainNotions_BesselShellMomentBounds_GPoint_nonneg_of_rep
import Theorems.hex_80.hex_66.Thm_Formalism_MainNotions_BesselShellMomentBounds_alf_pos
import Theorems.hex_ca.hex_d1.Thm_Formalism_MainNotions_BesselShellMomentBounds_exists_rep_of_orbSq
import Theorems.hex_4d.hex_5b.Thm_Formalism_MainNotions_BesselShellMomentBounds_plEmb_Gglob
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e4.hex_b8.Thm_Formalism_MainNotions_TheoremBConstants_alfProd_inv_le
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BesselExpansion
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds Formalism.MainNotions.RotatedPoints Formalism.MainNotions.S.Pv.Frames
variable (D : D7)
variable {D}
namespace Formalism.L2.SG.Pf.BesselExpansion
theorem _root_.solution {Ch Cg dist C : ℝ} {A e : ℕ} {T T' : ℕ} {b : ℝ} {v : D.what₂.Tau} {L : LocBessel D.R.k D.R.rS}
    {f : Mx D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp)} {μsec : ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ}
    (hCg : 2 ≤ Cg) (hok : PlaceOKR D Ch Cg T T' b dist v L f μsec)
    (γ : Point D.host.E (D.R.rS + 1)) (hγ : IsBPt D T T' γ) (p : Point ℂ (D.R.rS + 1))
    (hGp : Gpt (T : ℝ) (T' : ℝ) p = Gpt (T : ℝ) (T' : ℝ) (ptLoc D v γ))
    (hwp : ptWeight D.R.k D.R.rS (T : ℝ) (T' : ℝ) p = nLoc D T T' v γ)
    (hB : Gpt (T : ℝ) (T' : ℝ) p ≠ 0 →
      ENNReal.ofReal (ptWeight D.R.k D.R.rS (T : ℝ) (T' : ℝ) p) * orbSq L f p ≤
        ENNReal.ofReal (b ^ (C * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ e) * max 1 (1 / Gpt (T : ℝ) (T' : ℝ) p) ^ A) *
          jNorm2 L f μsec) :
    ENNReal.ofReal (nLoc D T T' v γ) * orbSq L f p ≤
      ENNReal.ofReal (b ^ (C * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ e) *
          (((b ^ (3 + Ch)) ^ ((2 * D.R.rS + 2) ^ 2)) ^ A * max 1 (1 / absV D v (Gglob D T T' γ)) ^ A)) *
        jNorm2 L f μsec := by
  by_cases h0 : orbSq L f p = 0
  · simp [h0]
  obtain ⟨hb2, hR1, hRd⟩ := frame_bounds hCg hok
  obtain ⟨g, hg⟩ := exists_rep_of_orbSq L f p h0
  have hG0 := GPoint_nonneg_of_rep L p g hg
  rw [hok.2.2.2.2.1, hok.2.2.2.2.2] at hG0
  set α : ℝ := ((∏ i : Fin D.R.rS, alf D i) ^ 2) ^ 2 with hαdef
  set gv : ℝ := Complex.normSq (plEmb D v (leadMinorK (ptMat γ) (D.R.rS + 1) le_rfl)) -
    (T : ℝ) * (T' : ℝ) * Complex.normSq (plEmb D v (leadMinorK (ptMat γ) D.R.rS (Nat.le_succ _))) with hgvdef
  have hGeq : Gpt (T : ℝ) (T' : ℝ) p = α * gv := by rw [hGp, GPoint_loc]
  have hα : 0 < α := by
    have := Finset.prod_pos (s := Finset.univ) (fun (i : Fin D.R.rS) _ => alf_pos D i)
    positivity
  have hgvC : plEmb D v (Gglob D T T' γ) = (gv : ℂ) := plEmb_Gglob D T T' v γ
  have hgv0 : gv ≠ 0 := by
    intro h
    apply (map_ne_zero (plEmb D v)).2 hγ.2.1
    rw [hgvC, h, Complex.ofReal_zero]
  have hGne : Gpt (T : ℝ) (T' : ℝ) p ≠ 0 := by rw [hGeq]; exact mul_ne_zero hα.ne' hgv0
  have hGpos : 0 < Gpt (T : ℝ) (T' : ℝ) p := lt_of_le_of_ne hG0 (Ne.symm hGne)
  have hgpos : 0 < gv := by
    by_contra hc
    push_neg at hc
    nlinarith
  have habs : absV D v (Gglob D T T' γ) = gv := by
    unfold absV
    rw [hgvC, Complex.norm_real, Real.norm_of_nonneg hgpos.le]
  have main := hB hGne
  rw [hwp] at main
  refine main.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  rw [habs, hGeq]
  have hb0 : 0 < b := by linarith
  have hm1 : max 1 α⁻¹ ≤ (b ^ (3 + Ch)) ^ ((2 * D.R.rS + 2) ^ 2) := by
    refine max_le (one_le_pow₀ hR1) ?_
    exact Formalism.MainNotions.TheoremBConstants.alfProd_inv_le D (b ^ (3 + Ch)) hR1 hRd D.R.rS (by omega)
  have hmax := max_one_div_mul_le α gv hα hgpos
  have hpow : max 1 (1 / (α * gv)) ^ A ≤
      ((b ^ (3 + Ch)) ^ ((2 * D.R.rS + 2) ^ 2)) ^ A * max 1 (1 / gv) ^ A := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) (hmax.trans ?_) A
    exact mul_le_mul_of_nonneg_right hm1 (le_trans zero_le_one (le_max_left _ _))
  have hbC : 0 ≤ b ^ (C * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ e) := Real.rpow_nonneg hb0.le _
  exact mul_le_mul_of_nonneg_left hpow hbC
end Formalism.L2.SG.Pf.BesselExpansion
