-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.cvA_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:44:46.885296+00:00
-- url     : https://prove2.me/submissions/43e9221f-f0e1-47ba-a619-240b06325463

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_7a.hex_c2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_NormSubOneLeOfHsdA
import Theorems.hex_33.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_continuous_umatA
import Theorems.hex_b5.hex_fa.Thm_ReciprocityTheory_ChartRestriction_DS_isClosedEmbedding_umatA
import Theorems.hex_7f.hex_44.Thm_ReciprocityTheory_ChartRestriction_DS_integrable_cvA
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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


section
noncomputable section
open Finset Matrix MeasureTheory Topology
open scoped ContDiff
namespace ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
private theorem muG_fin_lemma_3 (e : Fin n → Bool) : IsFiniteMeasureOnCompacts (Formalism.REAL.muG e) := by
  first
  | infer_instance
  | (unfold Formalism.REAL.muG; infer_instance)
  | (simp only [Formalism.REAL.muG]; infer_instance)
section Bump
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
end Bump
end ReciprocityTheory.ChartRestriction.DS
end
end

set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Topology
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) {φ : Matrix (Fin n) (Fin n) ℂ → ℝ} (hφc : Continuous φ)
    (hφs : HasCompactSupport φ) (hφ0 : ∀ g, 0 ≤ φ g)
    (hφ1 : ∫ g : Formalism.REAL.UJ ε, φ (Formalism.MainNotions.S.umat g) ∂(Formalism.REAL.muG ε) = 1) {w : H} {η : ℝ}
    (hη : ∀ g : Formalism.REAL.UJ ε, φ (Formalism.MainNotions.S.umat g) ≠ 0 → ‖σ (Formalism.MainNotions.S.umat g) w - w‖ ≤ η) :
    ‖cvA ε σ (fun g => (φ g : ℂ)) w - w‖ ≤ η := by
  haveI := muG_fin_lemma_3 ε
  have hψi : Integrable (fun g : Formalism.REAL.UJ ε => φ (Formalism.MainNotions.S.umat g)) (Formalism.REAL.muG ε) :=
    (hφc.comp (continuous_umatA ε)).integrable_of_hasCompactSupport
      (hφs.comp_isClosedEmbedding (isClosedEmbedding_umatA ε))
  have hψc : Integrable (fun g : Formalism.REAL.UJ ε => ((φ (Formalism.MainNotions.S.umat g) : ℝ) : ℂ)) (Formalism.REAL.muG ε) :=
    hψi.ofReal
  have hI1 : Integrable (fun g : Formalism.REAL.UJ ε => ((φ (Formalism.MainNotions.S.umat g) : ℂ)) • σ (Formalism.MainNotions.S.umat g) w)
      (Formalism.REAL.muG ε) :=
    integrable_cvA hσ (α := fun g => (φ g : ℂ)) (Complex.continuous_ofReal.comp hφc)
      (hφs.comp_left Complex.ofReal_zero) w
  have hI2 : Integrable (fun g : Formalism.REAL.UJ ε => ((φ (Formalism.MainNotions.S.umat g) : ℂ)) • w) (Formalism.REAL.muG ε) :=
    hψc.smul_const w
  have hw : w = ∫ g : Formalism.REAL.UJ ε, ((φ (Formalism.MainNotions.S.umat g) : ℂ)) • w ∂(Formalism.REAL.muG ε) := by
    rw [integral_smul_const]
    first
    | rw [integral_ofReal, hφ1, Complex.ofReal_one, one_smul]
    | rw [integral_complex_ofReal, hφ1, Complex.ofReal_one, one_smul]
  have hdiff : ∫ g : Formalism.REAL.UJ ε, ((φ (Formalism.MainNotions.S.umat g) : ℂ)) • (σ (Formalism.MainNotions.S.umat g) w - w) ∂(Formalism.REAL.muG ε)
      = cvA ε σ (fun g => (φ g : ℂ)) w - w := by
    simp_rw [smul_sub]
    rw [integral_sub hI1 hI2, ← hw]
    rfl
  rw [← hdiff]
  calc ‖∫ g : Formalism.REAL.UJ ε, ((φ (Formalism.MainNotions.S.umat g) : ℂ)) • (σ (Formalism.MainNotions.S.umat g) w - w) ∂(Formalism.REAL.muG ε)‖
      ≤ ∫ g : Formalism.REAL.UJ ε, φ (Formalism.MainNotions.S.umat g) * η ∂(Formalism.REAL.muG ε) := by
        refine norm_integral_le_of_norm_le (hψi.mul_const η) (ae_of_all _ (fun g => ?_))
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hφ0 _)]
        by_cases h0 : φ (Formalism.MainNotions.S.umat g) = 0
        · rw [h0]
          simp
        · exact mul_le_mul_of_nonneg_left (hη g h0) (hφ0 _)
    _ = η := by rw [integral_mul_const, hφ1, one_mul]
end ReciprocityTheory.ChartRestriction.DS
