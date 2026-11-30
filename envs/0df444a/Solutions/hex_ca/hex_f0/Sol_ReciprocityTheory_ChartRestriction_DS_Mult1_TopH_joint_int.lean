-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.joint_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:43:01.090215+00:00
-- url     : https://prove2.me/submissions/fb1f9166-a499-4128-ad8e-83ba15067747

import Definitions.hex_a6.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_SigIntIntegrable
import Definitions.hex_a2.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_BeIntIntegrableOf
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b3.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_C_nonneg
import Theorems.hex_d7.hex_62.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_KH_pos
import Theorems.hex_a1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_ae_G
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_aesm_G
import Theorems.hex_04.hex_fb.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gN_integrable
import Theorems.hex_6d.hex_b7.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gN_nonneg
import Theorems.hex_c3.hex_e5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gN_pos
import Theorems.hex_db.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_int_ind
import Theorems.hex_12.hex_39.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_orbit_bound
import Theorems.hex_cf.hex_27.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_sig_aesm
import Theorems.hex_c9.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_test_bound
import Theorems.hex_4c.hex_f3.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_test_cont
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
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
theorem _root_.solution (D : RealPlaceData k r Wp Wp) (X : SigData k r) (hGN : GNIntSharp)
    (ha0 : 0 ≤ X.a) {b Cl : ℝ} (hCl0 : 0 ≤ Cl) (hab : AB k r ≤ X.a - b) (Λ : X.Hs → ℂ)
    (hlm : AEStronglyMeasurable (fun y : Mt k r => Λ (X.σ (Matrix.of y) X.w)) D.μG)
    (hCl : ∀ y ∈ GV k r, ‖Λ (X.σ y X.w)‖ ≤ Cl * gN y ^ b) {φ : Mat k r → ℂ} (hφ : IsTestG φ) :
    Integrable (fun z : Mt k r × Mt k r => φ (Matrix.of z.2) *
      ⟪X.σ (Matrix.of z.1) X.w, X.σ (Matrix.of z.2) X.w⟫_ℂ * Λ (X.σ (Matrix.of z.1) X.w))
      (D.μG.prod D.μG) := by
  have sG := (⟨fun K hK => D.haarG.finite_compact K hK⟩ : IsFiniteMeasureOnCompacts D.μG)
  obtain ⟨K, hK, M, hM0, R, hR0, hRK, hM⟩ := test_bound hφ
  have a1 : AEStronglyMeasurable (fun z : Mt k r × Mt k r => φ (Matrix.of z.2)) (D.μG.prod D.μG) :=
    (aesm_G D (test_cont hφ)).comp_snd
  have a2 : AEStronglyMeasurable (fun z : Mt k r × Mt k r =>
      ⟪X.σ (Matrix.of z.1) X.w, X.σ (Matrix.of z.2) X.w⟫_ℂ) (D.μG.prod D.μG) :=
    ((sig_aesm D X X.w).comp_fst).inner ((sig_aesm D X X.w).comp_snd)
  have a3 : AEStronglyMeasurable (fun z : Mt k r × Mt k r => Λ (X.σ (Matrix.of z.1) X.w))
      (D.μG.prod D.μG) := hlm.comp_fst
  have hint : Integrable (fun z : Mt k r × Mt k r =>
      (M * X.Cw * (KH k r ^ 2 * R) ^ X.a * Cl * gN (Matrix.of z.1) ^ (-(X.a - b))) *
        K.indicator (1 : Mat k r → ℝ) (Matrix.of z.2)) (D.μG.prod D.μG) :=
    ((gN_integrable D hGN hab).const_mul (M * X.Cw * (KH k r ^ 2 * R) ^ X.a * Cl)).mul_prod (int_ind D hK)
  refine hint.mono' ((a1.mul a2).mul a3) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_G D),
    Measure.quasiMeasurePreserving_snd.ae (ae_G D)] with z hz1 hz2
  have hKp : 0 ≤ (KH k r ^ 2 * R) ^ X.a := Real.rpow_nonneg (mul_nonneg (pow_pos KH_pos 2).le hR0) _
  have hCw := C_nonneg X.dec
  by_cases hxK : Matrix.of z.2 ∈ K
  · have hi : K.indicator (1 : Mat k r → ℝ) (Matrix.of z.2) = 1 := by simp [Set.indicator, hxK]
    have hφx : ‖φ (Matrix.of z.2)‖ ≤ M := by simpa [hi] using hM _ hz2
    have hO' : ‖⟪X.σ (Matrix.of z.1) X.w, X.σ (Matrix.of z.2) X.w⟫_ℂ‖ ≤
        X.Cw * ((KH k r ^ 2 * R) ^ X.a * gN (Matrix.of z.1) ^ (-X.a)) :=
      (orbit_bound X ha0 hz2 hz1).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (mul_nonneg (pow_pos KH_pos 2).le (gN_nonneg _))
          (mul_le_mul_of_nonneg_left (hRK _ hxK) (pow_pos KH_pos 2).le) ha0)
        (Real.rpow_nonneg (gN_nonneg _) _)) hCw)
    have hl := hCl _ hz1
    have e : gN (Matrix.of z.1) ^ (-(X.a - b)) =
        gN (Matrix.of z.1) ^ (-X.a) * gN (Matrix.of z.1) ^ b := by
      rw [← Real.rpow_add (gN_pos hz1)]; ring_nf
    rw [norm_mul, norm_mul, hi, mul_one, e]
    calc ‖φ (Matrix.of z.2)‖ * ‖⟪X.σ (Matrix.of z.1) X.w, X.σ (Matrix.of z.2) X.w⟫_ℂ‖ *
          ‖Λ (X.σ (Matrix.of z.1) X.w)‖
        ≤ M * (X.Cw * ((KH k r ^ 2 * R) ^ X.a * gN (Matrix.of z.1) ^ (-X.a))) *
          (Cl * gN (Matrix.of z.1) ^ b) :=
          mul_le_mul (mul_le_mul hφx hO' (norm_nonneg _) hM0) hl (norm_nonneg _)
            (mul_nonneg hM0 (mul_nonneg hCw (mul_nonneg hKp (Real.rpow_nonneg (gN_nonneg _) _))))
      _ = _ := by ring
  · have hi : K.indicator (1 : Mat k r → ℝ) (Matrix.of z.2) = 0 := by simp [Set.indicator, hxK]
    have hφx : φ (Matrix.of z.2) = 0 := by
      have := hM _ hz2; rw [hi, mul_zero] at this; exact norm_le_zero_iff.1 this
    rw [hφx, hi]
    simp
end ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
