-- Prove2me | solution 1 for GlobalTheory.C_dvd_trace_of_jacobian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:38:06.176695+00:00
-- url     : https://prove2.me/submissions/715dfaa7-eae5-4791-a341-cda7b992522f

import Mathlib
import Definitions.hex_cf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsUnitDetOfProductMapNeZero
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsTraceEqFormMulDiagonal
import Definitions.hex_57.hex_54.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantDvdTraceOfJacobianFiniteColength
import Theorems.hex_3c.hex_cf.Thm_GlobalTheory_TraceJacobian_det_notMem_span
import Theorems.hex_5e.hex_36.Thm_GlobalTheory_TraceJacobian_exists_eq_C_add_sum
import Theorems.hex_f6.hex_a1.Thm_GlobalTheory_TraceJacobian_exists_ringHom_eval
import Theorems.hex_83.hex_76.Thm_GlobalTheory_TraceJacobian_dvd_trace_of_ringHom
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_da.hex_b4.Thm_GlobalTheory_DiscrJacobian_der_tmul
import Theorems.hex_2c.hex_03.Thm_GlobalTheory_DiscrJacobian_exists_eq_C_add_sum
import Theorems.hex_db.hex_2e.Thm_GlobalTheory_DiscrJacobian_mu_tmul
import Theorems.hex_6a.hex_94.Thm_GlobalTheory_DiscrJacobian_pairing_tmul
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_6c.hex_66.Thm_GlobalTheory_PlaceInt_isAdicComplete_mvPowerSeries_finite
import Theorems.hex_7f.hex_79.Thm_GlobalTheory_PlaceInt_mem_maximalIdeal_mvPowerSeries_iff
import Theorems.hex_67.hex_5f.Thm_GlobalTheory_SocleDet_det_notMem_span
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_ab.hex_77.Thm_GlobalTheory_mvPowerSeries_eval_of_pow_mem
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
attribute [local simp] GlobalTheory.DiscrJacobian.der_tmul
attribute [local simp] GlobalTheory.DiscrJacobian.mu_tmul
attribute [local simp] GlobalTheory.DiscrJacobian.pairing_tmul
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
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
open IsLocalRing MvPowerSeries
open scoped TensorProduct
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V] (σ : Type) [Fintype σ] [DecidableEq σ] (φ : σ → MvPowerSeries σ V), (∀ j, MvPowerSeries.constantCoeff (φ j) = 0) → (∃ M : ℕ, Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ (ResidueField V))) ^ M ≤ Ideal.span (Set.range fun j => MvPowerSeries.map (residue V) (φ j))) → ∀ (δ : V) (U : (MvPowerSeries σ V)ˣ), δ ≠ 0 → Matrix.det (Matrix.of fun i j : σ => MvPowerSeries.pderiv V j (φ i)) = MvPowerSeries.C δ * (U : MvPowerSeries σ V) → ∀ (r : ℕ) (b : Fin r → MvPowerSeries σ V), (∀ f, ∃! cf : Fin r → MvPowerSeries σ V, f = ∑ i, MvPowerSeries.subst φ (cf i) * b i) → ∀ (f : MvPowerSeries σ V) (M : Matrix (Fin r) (Fin r) (MvPowerSeries σ V)), (∀ j, f * b j = ∑ i, MvPowerSeries.subst φ (M i j) * b i) → MvPowerSeries.C δ ∣ M.trace := by
  intro V _ _ _ _ _ σ _ _ φ h0 hM δ U _ hJ r b hb g M hg
  have hs : HasSubst φ := hasSubst_of_constantCoeff_zero h0
  let ι : MvPowerSeries σ V →ₐ[V] MvPowerSeries σ V := substAlgHom hs
  have hι : ∀ c, ι c = subst φ c := fun c => substAlgHom_apply hs c
  have hιX : ∀ j, ι (X j) = φ j := fun j => substAlgHom_X hs j
  have hιC : ∀ c, ι (C c) = C c := fun c => ι.commutes c
  have hcomp := PlaceInt.isAdicComplete_mvPowerSeries_finite (V := V) σ
  have hXm : ∀ j, (X j : MvPowerSeries σ V) ∈ maximalIdeal _ := fun j =>
    (PlaceInt.mem_maximalIdeal_mvPowerSeries_iff _).2 (by simp)
  obtain ⟨θ, hθC, hθX⟩ := TraceJacobian.exists_ringHom_eval (ι : MvPowerSeries σ V →+* _)
    (maximalIdeal _) X hXm
  have hθ : θ.comp (MvPowerSeries.map (C : V →+* MvPowerSeries σ V)) = RingHom.id _ :=
    (mvPowerSeries_eval_of_pow_mem _ (maximalIdeal _) σ X
      fun j => ⟨1, by simpa using hXm j⟩).2 inferInstance V _ _
      (fun t => by simp [hθC, hιC]) (fun j => by simp [hθX]) (fun j => rfl)
  have hθm : ∀ s, θ (MvPowerSeries.map C s) = s := fun s => RingHom.congr_fun hθ s
  have hcc : ∀ c, constantCoeff (ι c) = constantCoeff c := fun c => by
    obtain ⟨u, hu⟩ := TraceJacobian.exists_eq_C_add_sum c
    conv_lhs => rw [hu]
    simp [hιC, hιX, h0]
  refine TraceJacobian.dvd_trace_of_ringHom θ (ι : MvPowerSeries σ V →+* _) hθC
    (fun s => ⟨_, hθm s⟩) (fun i => MvPowerSeries.map C (φ i) - C (X i))
    (fun i => by simp [hθm, hθC, hιX])
    ((residue _).comp ((C : V →+* MvPowerSeries σ V).comp constantCoeff)) (fun s => ?_)
    (fun a ha hdet => ?_) (C δ) U ?_ b (by simpa only [← hι, RingHom.coe_coe] using hb) g M
    (by simpa only [← hι, RingHom.coe_coe] using hg)
  · obtain ⟨u, hu⟩ := TraceJacobian.exists_eq_C_add_sum s
    have : constantCoeff (θ s) = constantCoeff (constantCoeff s) := by
      conv_lhs => rw [hu]
      simp [hθC, hθX, hcc]
    simp only [RingHom.comp_apply, this]
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
      PlaceInt.mem_maximalIdeal_mvPowerSeries_iff]
    simp
  · obtain ⟨N, hN⟩ := hM
    let red : MvPowerSeries σ V →+* MvPowerSeries σ (ResidueField V) :=
      MvPowerSeries.map (residue V)
    refine TraceJacobian.det_notMem_span (ResidueField V) σ N (fun j => red (φ j))
      (red.mapMatrix a) (fun i => ?_)
      (fun i => hN (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) N)) ?_
    · have h1 := ha i
      simp only [map_sub, constantCoeff_map, h0, map_zero, constantCoeff_C, zero_sub, map_neg,
        RingHom.coe_coe, hιX, hθX, mul_neg, Finset.sum_neg_distrib, neg_inj] at h1
      rw [h1]
      simp [red]
    · rw [← RingHom.map_det]
      refine Ideal.mem_comap.1
        ((Ideal.map_le_iff_le_comap (K := Ideal.comap red _)).2 (fun c hc => ?_) hdet)
      obtain ⟨u, hu⟩ := TraceJacobian.exists_eq_C_add_sum c
      rw [PlaceInt.mem_maximalIdeal_mvPowerSeries_iff, ← residue_eq_zero_iff] at hc
      rw [Ideal.mem_comap, Ideal.mem_comap, hu]
      simp only [RingHom.coe_coe, map_add, map_sum, map_mul, hιC, hιX]
      refine add_mem ?_ (Ideal.sum_mem _ fun j _ =>
        Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩))
      simp [red, hc]
  · rw [RingHom.coe_coe, hιC, ← hJ, RingHom.map_det]
    congr 1
    ext i j : 2
    have : pderiv _ j (MvPowerSeries.map (C : V →+* MvPowerSeries σ V) (φ i) - C (X i))
        = MvPowerSeries.map C (pderiv V j (φ i)) := by
      ext m : 1
      simp [coeff_pderiv, coeff_C]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [this, hθm]
end GlobalTheory
