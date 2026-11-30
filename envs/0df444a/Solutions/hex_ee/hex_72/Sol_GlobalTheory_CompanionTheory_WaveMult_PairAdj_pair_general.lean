-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.PairAdj.pair_general
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:17:26.142714+00:00
-- url     : https://prove2.me/submissions/204afe01-3d4a-46ec-9890-8c6060e947a1

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_0e.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerIntegralLeft
import Theorems.hex_c4.hex_3b.Thm_GlobalTheory_CompanionTheory_WaveMult_PairAdj_inner_integral_left
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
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
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.PairAdj
variable {Γ V : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
  [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
  (μ : Measure Γ) [μ.IsMulRightInvariant] [μ.IsInvInvariant] [IsFiniteMeasureOnCompacts μ] [SFinite μ]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
namespace GlobalTheory.CompanionTheory.WaveMult.PairAdj
theorem _root_.solution (K : Γ → V →L[ℂ] V) (F H : Γ → V) (hK : Continuous K) (hF : Continuous F)
    (hH : Continuous H) (cK : HasCompactSupport K) (cF : HasCompactSupport F) (cH : HasCompactSupport H) :
    ∫ x, ⟪∫ y, ContinuousLinearMap.adjoint (K y⁻¹) (F (x * y)) ∂μ, H x⟫_ℂ ∂μ
      = ∫ x, ⟪F x, ∫ y, K y (H (x * y)) ∂μ⟫_ℂ ∂μ := by
  have hadj : Continuous fun y : Γ => ContinuousLinearMap.adjoint (K y⁻¹) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := V) (F := V)).continuous.comp (hK.comp continuous_inv)

  have i1 : ∀ x, Integrable (fun y => ContinuousLinearMap.adjoint (K y⁻¹) (F (x * y))) μ := by
    intro x
    refine Continuous.integrable_of_hasCompactSupport
      (hadj.clm_apply (hF.comp (continuous_const.mul continuous_id))) ?_
    have c1 : HasCompactSupport fun y => F (x * y) := cF.comp_homeomorph (Homeomorph.mulLeft x)
    refine c1.mono (fun y hy => ?_)
    simp only [Function.mem_support, ne_eq] at hy ⊢
    intro h0
    exact hy (by rw [h0, map_zero])
  have i2 : ∀ x, Integrable (fun y => K y (H (x * y))) μ := by
    intro x
    refine Continuous.integrable_of_hasCompactSupport
      (hK.clm_apply (hH.comp (continuous_const.mul continuous_id))) ?_
    refine cK.mono (fun y hy => ?_)
    simp only [Function.mem_support, ne_eq] at hy ⊢
    intro h0
    exact hy (by rw [h0]; simp)

  have jA : Integrable (Function.uncurry fun x y : Γ => ⟪F (x * y⁻¹), K y (H x)⟫_ℂ) (μ.prod μ) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · have c1 : Continuous fun p : Γ × Γ => F (p.1 * p.2⁻¹) :=
        hF.comp (continuous_fst.mul continuous_snd.inv)
      have c2 : Continuous fun p : Γ × Γ => K p.2 (H p.1) :=
        (hK.comp continuous_snd).clm_apply (hH.comp continuous_fst)
      exact c1.inner c2
    · refine HasCompactSupport.intro (cH.isCompact.prod cK.isCompact) (fun p hp => ?_)
      have : H p.1 = 0 ∨ K p.2 = 0 := by
        by_contra hc
        push_neg at hc
        exact hp ⟨subset_tsupport _ hc.1, subset_tsupport _ hc.2⟩
      rcases this with h0 | h0 <;> simp [Function.uncurry, h0]
  have jB : Integrable (Function.uncurry fun x y : Γ => ⟪F x, K y (H (x * y))⟫_ℂ) (μ.prod μ) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · have c2 : Continuous fun p : Γ × Γ => K p.2 (H (p.1 * p.2)) :=
        (hK.comp continuous_snd).clm_apply (hH.comp (continuous_fst.mul continuous_snd))
      exact (hF.comp continuous_fst).inner c2
    · refine HasCompactSupport.intro (cF.isCompact.prod cK.isCompact) (fun p hp => ?_)
      have : F p.1 = 0 ∨ K p.2 = 0 := by
        by_contra hc
        push_neg at hc
        exact hp ⟨subset_tsupport _ hc.1, subset_tsupport _ hc.2⟩
      rcases this with h0 | h0 <;> simp [Function.uncurry, h0]
  calc ∫ x, ⟪∫ y, ContinuousLinearMap.adjoint (K y⁻¹) (F (x * y)) ∂μ, H x⟫_ℂ ∂μ
      = ∫ x, ∫ y, ⟪F (x * y⁻¹), K y (H x)⟫_ℂ ∂μ ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only
        rw [inner_integral_left (i1 x) (H x),
          ← integral_inv_eq_self (fun y => ⟪F (x * y⁻¹), K y (H x)⟫_ℂ) μ]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [inv_inv]
        exact ContinuousLinearMap.adjoint_inner_left _ _ _
    _ = ∫ y, ∫ x, ⟪F (x * y⁻¹), K y (H x)⟫_ℂ ∂μ ∂μ := integral_integral_swap jA
    _ = ∫ y, ∫ x, ⟪F x, K y (H (x * y))⟫_ℂ ∂μ ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only
        rw [← integral_mul_right_eq_self (fun x => ⟪F (x * y⁻¹), K y (H x)⟫_ℂ) y]
        simp only [mul_inv_cancel_right]
    _ = ∫ x, ∫ y, ⟪F x, K y (H (x * y))⟫_ℂ ∂μ ∂μ := (integral_integral_swap jB).symm
    _ = ∫ x, ⟪F x, ∫ y, K y (H (x * y)) ∂μ⟫_ℂ ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        exact integral_inner (i2 x) (F x)
end GlobalTheory.CompanionTheory.WaveMult.PairAdj
