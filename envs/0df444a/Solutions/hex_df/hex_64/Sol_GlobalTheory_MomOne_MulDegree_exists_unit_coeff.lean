-- Prove2me | solution 1 for GlobalTheory.MomOne.MulDegree.exists_unit_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:23:06.938438+00:00
-- url     : https://prove2.me/submissions/937e56db-2061-46d9-8021-5f9e928faaa5

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_1f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsNumeratorOfInvolution
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_ed.hex_88.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormLeOfDistinct
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_6e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralWeierstrassChartXyUnitSeries
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Definitions.hex_fb.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUnitCoeffMulSeriesLeNorm
import Theorems.hex_85.hex_18.Thm_GlobalTheory_MomOne_MulDegree_exists_points
import Theorems.hex_a1.hex_c5.Thm_GlobalTheory_MomOne_MulDegree_exists_rational
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_MomOne_MulDegree_coeff_le_of_values
import Theorems.hex_34.hex_fa.Thm_GlobalTheory_MomOne_MulDegree_BdT_mul
import Theorems.hex_cf.hex_07.Thm_GlobalTheory_MomOne_MulDegree_BdT_of_bd
import Theorems.hex_fe.hex_64.Thm_GlobalTheory_MomOne_MulDegree_BdT_sq
import Theorems.hex_b0.hex_e1.Thm_GlobalTheory_MomOne_MulDegree_exists_cube
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_MomOne_MulDegree_norm_le_of_bdT
import Theorems.hex_95.hex_21.Thm_GlobalTheory_MomOne_MulDegree_bd_sum
import Theorems.hex_2c.hex_18.Thm_GlobalTheory_MomOne_MulDegree_hat_equation
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0a.hex_4b.Thm_GlobalTheory_MomOne_ChartXY_IntLt_mul
import Theorems.hex_98.hex_b4.Thm_GlobalTheory_MomOne_ChartXY_chart_xy
import Theorems.hex_35.hex_7c.Thm_GlobalTheory_MomOne_TaylorRead_hat_laws
import Theorems.hex_4a.hex_b7.Thm_GlobalTheory_MomOne_TorsionReduction_torsion_integral_and_distinct
import Theorems.hex_74.hex_f8.Thm_GlobalTheory_MomOne_uw_elliptic_flow
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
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
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.MulDegree
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.MulDegree
theorem _root_.solution : ∀ (q : ℕ) [Fact q.Prime] (M : Mdl q) (ℓ : ℂ_[q]⟦X⟧) (β : ℂ) (N : ℕ), M.Chart ℓ → β ≠ 0 → (∀ l ∈ M.L.lattice, β * l ∈ M.L.lattice) → (N : ℂ) = β * conj β → Bd 1 (hat M.ι ℓ (fun z => M.u (β * z))) → ∃ n ≤ N, ‖coeff n (hat M.ι ℓ (fun z => M.u (β * z)))‖ = 1 := by
  intro q hq M ℓ β N hch hβ hL hN hb
  by_contra hcon
  push Not at hcon
  have hM := hch.1
  have hℓ := hch.2.1
  obtain ⟨hc, h₁, h₂, h₃, h₄, h₆, -⟩ := id hM
  obtain ⟨A, D, hA, hD, hAD⟩ := exists_rational M hc β N hβ hL hN
  obtain ⟨hℓ1, v, xs, ys, -, hxs, -, -, hxs0, -, -, -, -, hxy⟩ := GlobalTheory.MomOne.ChartXY.chart_xy q M ℓ hch
  obtain ⟨-, -, -, -, hu0, hw0, hu', -, hs⟩ := GlobalTheory.MomOne.uw_elliptic_flow q M hM
  obtain ⟨hu, hw, -, -, hev, -⟩ := hs 0 (Or.inl (zero_mem _))
  obtain ⟨-, -, -, -, -, hsc, -⟩ := GlobalTheory.MomOne.TaylorRead.hat_laws q M.ι ℓ hℓ
  have hℓ' : constantCoeff (C (M.ι β) * ℓ) = 0 := by simp [hℓ]
  obtain ⟨H', hc', -, hcc', -⟩ := GlobalTheory.MomOne.TaylorRead.hat_laws q M.ι _ hℓ'

  have hub : AnalyticAt ℂ (fun z => M.u (β * z)) 0 :=
    AnalyticAt.comp (g := M.u) (f := fun z => β * z) (by simpa using hu) (by fun_prop)
  have hwb : AnalyticAt ℂ (fun z => M.w (β * z)) 0 :=
    AnalyticAt.comp (g := M.w) (f := fun z => β * z) (by simpa using hw) (by fun_prop)
  have ht : Filter.Tendsto (fun z : ℂ => β * z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Filter.Tendsto (fun z : ℂ => β * z) (𝓝 0) (𝓝 (β * 0)) := (by fun_prop : Continuous _).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact mul_ne_zero hβ hz
  have key := hxy _ A 0 N hub hA (by simp) _ hwb D N hD (by
    filter_upwards [ht.eventually hev] with z hz
    have := (hAD z hz.1).2
    simp only [Polynomial.eval_zero, zero_mul, add_zero]
    rw [← this, ← hz.2.2.1]; ring)
  rw [hsc _ β hu] at hb hcon key
  rw [hsc _ β hw] at key
  set b := hat M.ι (C (M.ι β) * ℓ) M.u with hbdef
  set w := hat M.ι (C (M.ι β) * ℓ) M.w with hwdef
  obtain ⟨e, he, hwe⟩ := exists_cube b w _ _ _ _ _ h₁ h₂ h₃ h₄ h₆ hb (by rw [hbdef, hcc', hu0, map_zero])
    (by rw [hwdef, hcc', hw0, map_zero]) (hat_equation M hM _ hℓ')
  have hb0 : b ≠ 0 := fun h0 => by
    have := (H' M.u (fun _ => 0) hu (by fun_prop)).2.2.2 (by simp [hβ, hℓ1]) (by rw [hc', ← hbdef, h0]; simp)
    have := this.deriv_eq
    rw [hu'] at this
    exact hc (by simpa using this)
  set Dh := ∑ i ∈ Finset.range (N + 1), C (M.ι (D.coeff i)) * X ^ (2 * (N - i)) * xs ^ i with hDh
  set Ah := ∑ i ∈ Finset.range (N + 1), C (M.ι (A.coeff i)) * X ^ (2 * (N - i)) * xs ^ i with hAh
  have hsum : ∑ i ∈ Finset.range (N + 1), (C (M.ι (A.coeff i)) * X ^ (2 * (N - i) + 3) * xs ^ i +
      C (M.ι ((0 : Polynomial ℂ).coeff i)) * X ^ (2 * (N - i)) * xs ^ i * ys) = X ^ 3 * Ah := by
    rw [hAh, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Polynomial.coeff_zero, map_zero, zero_mul, add_zero]
    ring
  rw [hsum, hwe] at key
  have key2 : Dh = b * b * (e * Ah) := by
    refine mul_left_cancel₀ (mul_ne_zero hb0 (pow_ne_zero (2 * N + 3) X_ne_zero)) ?_
    rw [key]; ring

  obtain ⟨n, hn, hnmax⟩ := Finset.exists_max_image (Finset.range (N + 1)) (fun n => ‖coeff n b‖) (by simp)
  have hr : ‖coeff n b‖ < 1 := lt_of_le_of_ne (hb n) (hcon n (by simpa [Nat.lt_succ_iff] using hn))
  obtain ⟨m, hm, hmmax⟩ := Finset.exists_max_image (Finset.range (N + 1)) (fun n => ‖M.ι (D.coeff n)‖) (by simp)
  have hDc : ∀ i, ‖M.ι (D.coeff i)‖ ≤ ‖M.ι (D.coeff m)‖ := fun i => by
    by_cases hi : i ≤ N
    · exact hmmax i (by simpa [Nat.lt_succ_iff] using hi)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp

  obtain ⟨K, P, hK, hKP, hβP, hPP⟩ := exists_points M.L β hβ hL q (N + 1) hq.out
  obtain ⟨hint, hdist⟩ := GlobalTheory.MomOne.TorsionReduction.torsion_integral_and_distinct q M K hM hK
  have hP : ∀ i < N + 1, P i ∉ M.L.lattice := fun i hi h => hβP i hi (hL _ h)
  have hAc : ∀ i, ‖M.ι (A.coeff i)‖ ≤ ‖M.ι (D.coeff m)‖ := by
    have := coeff_le_of_values ‖M.ι (D.coeff m)‖ (norm_nonneg _) (fun i => M.ι (M.x (P i))) (N + 1)
      (A.map (M.ι : ℂ →+* ℂ_[q]))
      (Polynomial.degree_map_le.trans_lt (Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast by omega)))
      (fun i hi => hint _ (hKP i) (hP i hi))
      (fun i hi j hj hij => hdist _ _ (hKP i) (hKP j) (hP i hi) (hP j hj) (hPP i hi j hj hij).1 (hPP i hi j hj hij).2)
      (fun i hi => ?_)
    · simpa using this
    · have e1 : (A.map (M.ι : ℂ →+* ℂ_[q])).eval (M.ι (M.x (P i))) = M.ι (A.eval (M.x (P i))) :=
        Polynomial.eval_map_apply (p := A) (M.ι : ℂ →+* ℂ_[q]) (M.x (P i))
      rw [e1, ← (hAD _ (hβP i hi)).2, map_mul, norm_mul]
      have e2 : ‖M.ι (M.x (β * P i))‖ ≤ 1 := hint _ (by rw [mul_left_comm]; exact hL _ (hKP i)) (hβP i hi)
      have e3 : ‖M.ι (D.eval (M.x (P i)))‖ ≤ ‖M.ι (D.coeff m)‖ := by
        rw [Polynomial.eval_eq_sum_range, map_sum]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun l _ => ?_
        rw [map_mul, map_pow, norm_mul, norm_pow]
        simpa using mul_le_mul (hDc l) (pow_le_one₀ (norm_nonneg _) (hint _ (hKP i) (hP i hi)) (n := l))
          (by positivity) (norm_nonneg _)
      simpa using mul_le_mul e2 e3 (norm_nonneg _) zero_le_one
  have hAh' : Bd ‖M.ι (D.coeff m)‖ Ah := bd_sum xs N _ _ (norm_nonneg _) hxs hAc
  have hbb : BdT (2 * (N + 1)) ‖coeff n b‖ (b * b) :=
    BdT.sq (norm_nonneg _) hb fun i hi => hnmax i (by simpa using hi)
  have hfin := hbb.mul (norm_nonneg _) (by positivity)
    ((BdT.of_bd he).mul zero_le_one (norm_nonneg _) (BdT.of_bd hAh'))
  rw [← key2, one_mul] at hfin
  have h5 := norm_le_of_bdT xs N (fun i => M.ι (D.coeff i)) _ hxs hxs0 (fun i hi => hfin i (by omega)) m
    (by simpa [Nat.lt_succ_iff] using hm)
  have h6 : ‖M.ι (D.coeff m)‖ ≤ 0 := by nlinarith [norm_nonneg (M.ι (D.coeff m))]
  have hD0 : D = 0 := by
    ext i
    simpa using (hDc i).trans h6
  exact (hAD _ (hβP 0 (by omega))).1 (by simp [hD0])
end GlobalTheory.MomOne.MulDegree
