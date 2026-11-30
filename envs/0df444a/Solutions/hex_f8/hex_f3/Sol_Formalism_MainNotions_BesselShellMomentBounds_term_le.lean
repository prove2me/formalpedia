-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.term_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:26:40.97491+00:00
-- url     : https://prove2.me/submissions/7c4a1e6e-1b2d-483b-abd0-09ba5e90825c

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_0f.hex_89.Thm_Formalism_MainNotions_BesselShellMomentBounds_wPt_eq_prod
import Theorems.hex_01.hex_40.Thm_Formalism_MainNotions_BesselShellMomentBounds_wPt_pos
import Theorems.hex_ef.hex_ae.Thm_Formalism_MainNotions_BesselShellMomentBounds_dLoc_nonneg
import Theorems.hex_5a.hex_7c.Thm_Formalism_MainNotions_BesselShellMomentBounds_ptWeightG_eq_prod
import Theorems.hex_be.hex_ec.Thm_Formalism_MainNotions_BesselShellMomentBounds_prod_absV_ge_one
import Theorems.hex_1d.hex_0f.Thm_Formalism_MainNotions_BesselShellMomentBounds_absV_G_le
import Theorems.hex_9d.hex_38.Thm_Formalism_MainNotions_BesselShellMomentBounds_nLoc_nonneg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_48.hex_25.Thm_Formalism_HermitianLatticeCounting_Final_ExpansionTerms_integral_norm_application
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open MeasureTheory Matrix Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.Pv.Frames
variable (D : D7)
variable {D}
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution {Ch Cg dist K : ℝ} {A : ℕ} {T T' : ℕ} {b : ℝ} (hK0 : 0 ≤ K) (X : BData D Ch Cg T T' b dist)
    (γ : Point D.host.E (D.R.rS + 1)) (hγ : IsBPt D T T' γ) (Wl : D.what₂.Tau → ℝ) (hWl : ∀ v, 0 ≤ Wl v)
    (hO : ∀ v, ENNReal.ofReal (wLoc D v γ ^ 2 * (1 + dLoc D v γ) ^ A * nLoc D T T' v γ * Wl v) *
        orbSq (X.L v) (X.f v) (turnPt (ptLoc D v γ)) ≤
      ENNReal.ofReal (K * max 1 (1 / absV D v (Gglob D T T' γ)) ^ A) * jNorm2 (X.L v) (X.f v) (X.μsec v)) :
    ENNReal.ofReal (wPt D γ * ptWeightG D (rhoReal D) T T' γ.1 * ∏ v, Wl v) * JSqRot D X γ ≤
      ENNReal.ofReal (wPt D γ)⁻¹ * (ENNReal.ofReal (K ^ Fintype.card D.what₂.Tau) * jSqG D X) := by
  by_cases hJ : JSqRot D X γ = 0
  · simp [hJ]
  have hn := nLoc_nonneg D X γ hJ
  have hw := wPt_pos D γ
  have h1 : ENNReal.ofReal (wPt D γ * ptWeightG D (rhoReal D) T T' γ.1 * ∏ v, Wl v) =
      ENNReal.ofReal (wPt D γ)⁻¹ *
        ENNReal.ofReal (wPt D γ ^ 2 * ptWeightG D (rhoReal D) T T' γ.1 * ∏ v, Wl v) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hw.le)]
    congr 1
    field_simp
  have h2 : ENNReal.ofReal (wPt D γ ^ 2 * ptWeightG D (rhoReal D) T T' γ.1 * ∏ v, Wl v) * JSqRot D X γ =
      ∏ v, (ENNReal.ofReal (wLoc D v γ ^ 2 * nLoc D T T' v γ * Wl v) * orbSq (X.L v) (X.f v) (turnPt (ptLoc D v γ))) := by
    rw [Finset.prod_mul_distrib,
      ← ENNReal.ofReal_prod_of_nonneg (fun v _ => mul_nonneg (mul_nonneg (sq_nonneg _) (hn v)) (hWl v)),
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow, ← wPt_eq_prod, ← ptWeightG_eq_prod]
    rfl
  have hd1 : ∀ v, 0 ≤ (1 + dLoc D v γ) ^ A := fun v => pow_nonneg (by have := dLoc_nonneg D v γ; linarith) _
  have h3 : ∀ v, ENNReal.ofReal ((1 + dLoc D v γ) ^ A) *
      (ENNReal.ofReal (wLoc D v γ ^ 2 * nLoc D T T' v γ * Wl v) * orbSq (X.L v) (X.f v) (turnPt (ptLoc D v γ))) ≤
      ENNReal.ofReal (K * max 1 (1 / absV D v (Gglob D T T' γ)) ^ A) * jNorm2 (X.L v) (X.f v) (X.μsec v) := by
    intro v
    have := hO v
    rw [← mul_assoc, ← ENNReal.ofReal_mul (hd1 v)]
    convert this using 3
    ring
  have h4 : (∏ v, ENNReal.ofReal ((1 + dLoc D v γ) ^ A)) *
      (∏ v, (ENNReal.ofReal (wLoc D v γ ^ 2 * nLoc D T T' v γ * Wl v) * orbSq (X.L v) (X.f v) (turnPt (ptLoc D v γ)))) ≤
      (∏ v, ENNReal.ofReal (K * max 1 (1 / absV D v (Gglob D T T' γ)) ^ A)) *
        ∏ v, jNorm2 (X.L v) (X.f v) (X.μsec v) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' (fun v _ => h3 v)
  rw [← h2,
    ← ENNReal.ofReal_prod_of_nonneg (fun v _ => hd1 v),
    ← ENNReal.ofReal_prod_of_nonneg (fun v _ => mul_nonneg hK0 (pow_nonneg (le_max_of_le_left zero_le_one) _)),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at h4

  have hG0 : ∀ v, 0 < absV D v (Gglob D T T' γ) := fun v =>
    norm_pos_iff.2 ((map_ne_zero (plEmb D v)).2 hγ.2.1)
  have hE := Formalism.HermitianLatticeCounting.Final.ExpansionTerms.integral_norm_application D.what₂.Tau (fun v => absV D v (Gglob D T T' γ))
    (fun v => plEmb D v (leadMinorK (ptMat γ) (D.R.rS + 1) le_rfl)) A hG0
    (prod_absV_ge_one D _ hγ.2.2 hγ.2.1) (fun v => absV_G_le D X γ hJ v)
  have hE' : ∏ v, max 1 (1 / absV D v (Gglob D T T' γ)) ^ A ≤ ∏ v, (1 + dLoc D v γ) ^ A := hE.1.trans hE.2
  set M : ℝ := ∏ v, (1 + dLoc D v γ) ^ A with hM
  have hM1 : 0 < M := Finset.prod_pos fun v _ => pow_pos (by have := dLoc_nonneg D v γ; linarith) _
  have h5 : ENNReal.ofReal M *
      (ENNReal.ofReal (wPt D γ ^ 2 * ptWeightG D (rhoReal D) T T' γ.1 * ∏ v, Wl v) * JSqRot D X γ) ≤
      ENNReal.ofReal M * (ENNReal.ofReal (K ^ Fintype.card D.what₂.Tau) * jSqG D X) := by
    refine h4.trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hM1.le]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left hE' (pow_nonneg hK0 _)
  have h6 := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hM1).ne' ENNReal.ofReal_ne_top).1 h5
  rw [h1, mul_assoc]
  exact mul_le_mul' le_rfl h6
end Formalism.MainNotions.BesselShellMomentBounds
