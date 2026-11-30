-- Prove2me | solution 1 for GlobalTheory.SepReal.CoefProjProof.coef_of_Q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:17:51.170245+00:00
-- url     : https://prove2.me/submissions/5e0e47e8-9e1e-4a30-a076-58efc812ad2f

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoefficientProjection
import Theorems.hex_2f.hex_82.Thm_GlobalTheory_SepReal_UnitaryMatrixFamily_rep_mul
import Theorems.hex_29.hex_b9.Thm_GlobalTheory_SepReal_UnitaryMatrixFamily_rep_norm
import Theorems.hex_8f.hex_8f.Thm_GlobalTheory_SepReal_UnitaryMatrixFamily_rep_inner
import Theorems.hex_92.hex_63.Thm_GlobalTheory_SepReal_UnitaryMatrixFamily_rep_inner_left
import Theorems.hex_0f.hex_ed.Thm_GlobalTheory_SepReal_UnitaryMatrixFamily_coef_continuous
import Theorems.hex_0a.hex_86.Thm_GlobalTheory_SepReal_CoefProjProof_schur_conv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
noncomputable section
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.CoefProjProof
open GlobalTheory.SepReal.UnitaryMatrixFamily
variable {n : ℕ} {ε' : Fin n → Bool} {H' K : Type} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
namespace GlobalTheory.SepReal.CoefProjProof
theorem _root_.solution (σ : Mat n → (H' →L[ℂ] H')) (ρ : Mat n → (K →L[ℂ] K)) (d : ℝ) (w : H') (Q : K →L[ℂ] K)
    (hσ : IsURepOn (UJset ε') σ) (hfd : IsFdeg (muG ε') σ d) (hρ : IsURepOn (UJset ε') ρ)
    (hi : Integrable (fun h => ⟪w, σ (umat h) w⟫_ℂ) (muG ε'))
    (hQ : ∀ x y, ⟪y, Q x⟫_ℂ = (d : ℂ) * ∫ h, star ⟪w, σ (umat h) w⟫_ℂ * ⟪y, ρ (umat h) x⟫_ℂ ∂muG ε')
    (x : K) (g : UJ ε') : ⟪Q x, ρ (umat g) (Q x)⟫_ℂ = ⟪w, σ (umat g) w⟫_ℂ * ⟪x, Q x⟫_ℂ := by
  set m := fun h : UJ ε' => ⟪w, σ (umat h) w⟫_ℂ with hm
  set c := fun k : UJ ε' => ⟪x, ρ (umat k) x⟫_ℂ with hc
  have hmc : Continuous m := coef_continuous hσ w w
  have hcc : Continuous c := coef_continuous hρ x x
  have hleft : ∀ y, ⟪Q x, y⟫_ℂ = (d : ℂ) * ∫ h, m h * ⟪ρ (umat h) x, y⟫_ℂ ∂muG ε' := by
    intro y
    rw [← inner_conj_symm, hQ, map_mul, ← integral_conj]
    simp only [Complex.conj_ofReal, map_mul, hm, RCLike.star_def, RCLike.conj_conj, inner_conj_symm]
  have hmid : ∀ h, ⟪ρ (umat h) x, ρ (umat g) (Q x)⟫_ℂ =
      (d : ℂ) * ∫ k, star (m (g⁻¹ * (h * k))) * c k ∂muG ε' := by
    intro h
    have e1 := rep_inner_left hρ g⁻¹ (ρ (umat h) x) (Q x)
    rw [inv_inv] at e1
    rw [← e1, ← rep_mul hρ, hQ]
    congr 1
    refine (integral_mul_left_eq_self _ (g⁻¹ * h)).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall fun k => ?_))
    simp only [hm, hc]
    rw [rep_mul hρ (g⁻¹ * h) k, rep_inner hρ, mul_assoc]
  set G := fun h k : UJ ε' => m h * star (m (g⁻¹ * (h * k))) * c k with hGdef
  have hP : Integrable (fun p : UJ ε' × UJ ε' => m p.1 * m (g⁻¹ * (p.1 * p.2))) ((muG ε').prod (muG ε')) :=
    (measurePreserving_prod_mul (muG ε') (muG ε')).integrable_comp_of_integrable
      (hi.mul_prod (hi.comp_mul_left g⁻¹))
  have hG : Integrable (Function.uncurry G) ((muG ε').prod (muG ε')) := by
    refine Integrable.mono' (hP.norm.mul_const (‖x‖ * ‖x‖)) ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have : Continuous (Function.uncurry G) :=
        ((hmc.comp continuous_fst).mul ((continuous_star.comp hmc).comp
          (continuous_const.mul (continuous_fst.mul continuous_snd)))).mul (hcc.comp continuous_snd)
      exact this.aestronglyMeasurable
    · simp only [Function.uncurry, hGdef, norm_mul, norm_star]
      gcongr
      refine (norm_inner_le_norm _ _).trans ?_
      rw [rep_norm hρ]
  have hswap := integral_integral_swap hG
  rw [hleft]
  simp_rw [hmid]
  have e2 : ∀ h, m h * ((d : ℂ) * ∫ k, star (m (g⁻¹ * (h * k))) * c k ∂muG ε') = (d : ℂ) * ∫ k, G h k ∂muG ε' := by
    intro h
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    simp only [hGdef]; ring
  simp_rw [e2]
  rw [integral_const_mul, hswap]
  have e3 : ∀ k, ∫ h, G h k ∂muG ε' = m g * star (m k) / d * c k := by
    intro k
    simp only [hGdef]
    rw [integral_mul_const]
    congr 1
    exact schur_conv σ d w hσ hfd g k
  simp_rw [e3]
  rw [hQ x x]
  have e4 : ∀ k, m g * star (m k) / d * c k = (m g / d) * (star (m k) * c k) := fun k => by ring
  simp_rw [e4]
  rw [integral_const_mul]
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast hfd.1.ne'
  simp only [hm, hc]
  field_simp
end GlobalTheory.SepReal.CoefProjProof
