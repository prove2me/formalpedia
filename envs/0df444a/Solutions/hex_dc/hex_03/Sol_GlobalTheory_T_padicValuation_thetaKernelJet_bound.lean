-- Prove2me | solution 1 for GlobalTheory.T.padicValuation_thetaKernelJet_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:12:06.420169+00:00
-- url     : https://prove2.me/submissions/241ce90d-2b0d-481b-a45a-62dcc3fe98f9

import Mathlib
import Definitions.hex_cb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicValuationThetaKernelJetBound
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_33.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicValuationThetaKernelJetBoundStatement
import Theorems.hex_2b.hex_e6.Thm_GlobalTheory_CurveAlgebraic_integral_j_and_algebraic_data
import Theorems.hex_68.hex_ea.Thm_GlobalTheory_CurveLattice_lattice_of_curve
import Theorems.hex_1f.hex_e4.Thm_GlobalTheory_EvenTheta_BddSer_mul
import Theorems.hex_1e.hex_ba.Thm_GlobalTheory_EvenTheta_DatumBasic_datum_basic
import Theorems.hex_76.hex_e0.Thm_GlobalTheory_EvenTheta_IntSer_bdd
import Theorems.hex_f2.hex_92.Thm_GlobalTheory_EvenTheta_IntSer_inv
import Theorems.hex_5a.hex_2c.Thm_GlobalTheory_EvenTheta_IntSer_mul
import Theorems.hex_5e.hex_9c.Thm_GlobalTheory_EvenTheta_IntSer_sq
import Theorems.hex_ea.hex_e6.Thm_GlobalTheory_EvenTheta_IntSer_sub
import Theorems.hex_b2.hex_c7.Thm_GlobalTheory_EvenTheta_IsLat_differentiable
import Theorems.hex_6a.hex_7c.Thm_GlobalTheory_EvenTheta_IsLat_sg_eq_zero
import Theorems.hex_41.hex_50.Thm_GlobalTheory_EvenTheta_IsLat_sg_law
import Theorems.hex_a0.hex_d6.Thm_GlobalTheory_EvenTheta_IsLat_sg_neg
import Theorems.hex_f0.hex_f9.Thm_GlobalTheory_EvenTheta_IsLat_sqTh_mul
import Theorems.hex_8b.hex_c7.Thm_GlobalTheory_EvenTheta_IsLat_wpF_add_of_mem
import Theorems.hex_eb.hex_fb.Thm_GlobalTheory_EvenTheta_Param_sqTh_atU
import Theorems.hex_99.hex_ee.Thm_GlobalTheory_EvenTheta_SerRing_series_ring_laws
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_EvenTheta_atU_mul
import Theorems.hex_bb.hex_70.Thm_GlobalTheory_EvenTheta_atU_smul
import Theorems.hex_a4.hex_a6.Thm_GlobalTheory_EvenTheta_atU_sq
import Theorems.hex_00.hex_08.Thm_GlobalTheory_EvenTheta_evenThetaTwoTorsion_basic_properties
import Theorems.hex_e5.hex_17.Thm_GlobalTheory_EvenTheta_intSer_iff
import Theorems.hex_0b.hex_60.Thm_GlobalTheory_EvenTheta_int_C
import Theorems.hex_b2.hex_02.Thm_GlobalTheory_EvenTheta_int_X
import Theorems.hex_a2.hex_ce.Thm_GlobalTheory_EvenTheta_int_line
import Theorems.hex_5a.hex_9b.Thm_GlobalTheory_EvenTheta_lamC_coe
import Theorems.hex_41.hex_df.Thm_GlobalTheory_EvenTheta_lamC_mul
import Theorems.hex_d9.hex_d9.Thm_GlobalTheory_EvenTheta_lamC_neg_one
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_EvenTheta_lamC_one
import Theorems.hex_7a.hex_dd.Thm_GlobalTheory_EvenTheta_rational_lattice_point_zero
import Theorems.hex_fe.hex_ba.Thm_GlobalTheory_EvenTheta_thetaTranslation_zero
import Theorems.hex_af.hex_6d.Thm_GlobalTheory_EvenThetaTorsion_algebraicTaylor_torsionTranslate_evenTheta_alt
import Theorems.hex_a5.hex_a9.Thm_GlobalTheory_ExpJets_norm_jet_exp_neg_mul_le
import Theorems.hex_6d.hex_c2.Thm_GlobalTheory_ExpJets_norm_jet_mul_le
import Theorems.hex_48.hex_84.Thm_GlobalTheory_GenusOneDatum_exists_genusOne_datum
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type
import Theorems.hex_7e.hex_a4.Thm_GlobalTheory_IntDLog_int_dlog
import Theorems.hex_9c.hex_bb.Thm_GlobalTheory_NormSum_Term_Bd_add
import Theorems.hex_30.hex_cb.Thm_GlobalTheory_NormSum_Term_Bd_coe
import Theorems.hex_52.hex_12.Thm_GlobalTheory_NormSum_Term_Bd_intCast
import Theorems.hex_38.hex_69.Thm_GlobalTheory_NormSum_Term_Bd_mul
import Theorems.hex_81.hex_8d.Thm_GlobalTheory_NormSum_Term_Bd_prod_coe
import Theorems.hex_c2.hex_0f.Thm_GlobalTheory_NormSum_Term_Bd_zero
import Theorems.hex_ec.hex_05.Thm_GlobalTheory_NormSum_Term_contDiff_U_pullB
import Theorems.hex_66.hex_da.Thm_GlobalTheory_NormSum_Term_differentiable_evenTheta
import Theorems.hex_fd.hex_42.Thm_GlobalTheory_NormSum_Term_iteratedFDeriv_comb
import Theorems.hex_6c.hex_ce.Thm_GlobalTheory_NormSum_Term_map_minorZ
import Theorems.hex_8e.hex_49.Thm_GlobalTheory_NormSum_Term_minorZ_homogeneous
import Theorems.hex_c6.hex_07.Thm_GlobalTheory_NormSum_Term_norm_natCast_inv
import Theorems.hex_73.hex_05.Thm_GlobalTheory_NormSum_Term_rpow_collect
import Theorems.hex_aa.hex_ba.Thm_GlobalTheory_OddTheta_sgStar_laws
import Theorems.hex_fa.hex_cb.Thm_GlobalTheory_PadicComplexIso_exists_ringEquiv_extending
import Theorems.hex_88.hex_91.Thm_GlobalTheory_PositiveMeans_not_mem_lattice_of_isCMTorsionBasePoint
import Theorems.hex_de.hex_9b.Thm_GlobalTheory_ProductJets_AlgLe_mul
import Theorems.hex_ee.hex_42.Thm_GlobalTheory_ProductJets_AlgLe_nonneg
import Theorems.hex_3c.hex_d3.Thm_GlobalTheory_ProductJets_AlgLe_prod
import Theorems.hex_83.hex_4a.Thm_GlobalTheory_ProductJets_AlgLe_sum
import Theorems.hex_fd.hex_b3.Thm_GlobalTheory_ProductJets_U_pullB
import Theorems.hex_50.hex_e8.Thm_GlobalTheory_ProductJets_algLe_coord
import Theorems.hex_5b.hex_2d.Thm_GlobalTheory_ProductJets_differentiable_U1
import Theorems.hex_6b.hex_c2.Thm_GlobalTheory_ProductJets_exists_coord_of_mem_LaB
import Theorems.hex_ec.hex_73.Thm_GlobalTheory_PullBackSplit_IntSer_pow
import Theorems.hex_88.hex_00.Thm_GlobalTheory_PullBackSplit_int_mulBy_of_closure
import Theorems.hex_cd.hex_89.Thm_GlobalTheory_PullBackSplit_int_of_mul_reflect
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_PullBackSplit_neg_one_mem_closure
import Theorems.hex_22.hex_4f.Thm_GlobalTheory_PullBackSplit_norm_padicWeierstrassModelAbscissa_twoTorsion_le_one
import Theorems.hex_c6.hex_56.Thm_GlobalTheory_PullBackSplit_translate_sigma_star_neg
import Theorems.hex_c8.hex_67.Thm_GlobalTheory_SerTransport_transport
import Theorems.hex_ee.hex_f7.Thm_GlobalTheory_T_duplicationFormula_maxNorm_eq_cp_unitDiscriminant
import Theorems.hex_f1.hex_f9.Thm_GlobalTheory_T_kernelAtPrime_eq_sum_torsionTranslates
import Theorems.hex_0a.hex_21.Thm_GlobalTheory_T_latticeTranslate_halfPeriod_sigmaStar_pow_eight_mul_eq_one
import Theorems.hex_71.hex_bf.Thm_GlobalTheory_T_thetaOrder_parameterSeries_bounded
import Theorems.hex_8b.hex_4e.Thm_GlobalTheory_T_thetaTranslateProduct_sigmaStarPow_lattice_law
import Theorems.hex_e4.hex_9e.Thm_GlobalTheory_T_translate_modifiedSigma_two_mul_at_zero
import Theorems.hex_2d.hex_cf.Thm_GlobalTheory_ThetaConj_cmTheta_taylorCoeff_algebraic_and_conjugate
import Theorems.hex_17.hex_3c.Thm_GlobalTheory_ThetaPar_ModelPoint_lamC_neg_div_four
import Theorems.hex_79.hex_45.Thm_GlobalTheory_ThetaPar_ModelPoint_wpD_sq
import Theorems.hex_03.hex_87.Thm_GlobalTheory_ThetaParam_cocy_root
import Theorems.hex_b5.hex_e4.Thm_GlobalTheory_ThetaParam_constantCoeff_ePhi1
import Theorems.hex_d9.hex_4c.Thm_GlobalTheory_ThetaParam_integral_iff
import Theorems.hex_2f.hex_67.Thm_GlobalTheory_ThetaParam_logMv_eq
import Theorems.hex_28.hex_c2.Thm_GlobalTheory_ThetaParam_norm_lamC_inv
import Theorems.hex_05.hex_d4.Thm_GlobalTheory_ThetaParam_norm_lamC_root
import Theorems.hex_36.hex_42.Thm_GlobalTheory_ThetaParam_root_mem
import Theorems.hex_b3.hex_95.Thm_GlobalTheory_ThetaParam_thetaTranslation_comp_eq_cocycle_mul
import Theorems.hex_e6.hex_bb.Thm_GlobalTheory_ThetaParam_thetaTranslation_const_mul
import Theorems.hex_4d.hex_e8.Thm_GlobalTheory_ThetaParam_theta_param_integral
import Theorems.hex_83.hex_b6.Thm_GlobalTheory_ThetaTransl_cval_norm_periodic
import Theorems.hex_19.hex_59.Thm_GlobalTheory_TorsionHeight_dbl_complex
import Theorems.hex_31.hex_ae.Thm_GlobalTheory_TorsionHeight_lamC_eq
import Theorems.hex_5e.hex_3a.Thm_GlobalTheory_TorsionHeight_lattice_torsion_two_mul
import Theorems.hex_b4.hex_54.Thm_GlobalTheory_TorsionHeight_model_polys
import Theorems.hex_34.hex_5c.Thm_GlobalTheory_TorsionHeight_mu_pos
import Theorems.hex_d8.hex_45.Thm_GlobalTheory_TorsionHeight_setup
import Theorems.hex_8a.hex_d1.Thm_GlobalTheory_TorsionHeight_sigmaStarTranslate_zero_ne_zero_off_lattice
import Theorems.hex_76.hex_ef.Thm_GlobalTheory_TorsionJets_deriv_mem_iff
import Theorems.hex_86.hex_f4.Thm_GlobalTheory_TorsionJets_deriv_translate_mem
import Theorems.hex_30.hex_ad.Thm_GlobalTheory_TorsionJets_expPS_logOf
import Theorems.hex_23.hex_b5.Thm_GlobalTheory_TorsionJets_norm_jet_atU
import Theorems.hex_2c.hex_78.Thm_GlobalTheory_TorsionJets_norm_jet_atU_scale
import Theorems.hex_99.hex_c0.Thm_GlobalTheory_TorsionJets_norm_natCast_of_coprime
import Theorems.hex_f2.hex_06.Thm_GlobalTheory_TorsionJets_subst_expPS
import Theorems.hex_f5.hex_d8.Thm_P2M_GlobalTheory_ThetaParam_constantCoeff_subst__92d180a64856
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
namespace GlobalTheory.NormSum.Term
section
variable {p : ℕ} [Fact p.Prime] {lam : Qbar →+* ℂ_[p]}
theorem Bd.sum {ι : Type*} {B : ℝ} (hB : 0 ≤ B) (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, Bd lam B (f i)) :
    Bd lam B (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Bd lam B) (fun _ _ => Bd.add) (Bd.zero hB) h
end
end GlobalTheory.NormSum.Term
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
namespace GlobalTheory.NormSum.Term
section
variable {p : ℕ} [Fact p.Prime] {lam : Qbar →+* ℂ_[p]}
theorem bd_applyAt0 (D : D7) {a d n : ℕ} {B : ℝ} (hB : 0 ≤ B) (G : VC D a d → ℂ)
    (P : MvPolynomial (GL3Theta.Idx D a d) ℤ) (hP : P.IsHomogeneous n)
    (h : ∀ f : Fin n → GL3Theta.Idx D a d, Bd lam B (iteratedFDeriv ℂ n G 0 (fun i => coordV D (f i)))) :
    Bd lam B (GL3Theta.applyAt0 D (MvPolynomial.map (Int.castRingHom ℂ) P) G) := by
  have h' : ∀ m, m = n → ∀ f : Fin m → GL3Theta.Idx D a d,
      Bd lam B (iteratedFDeriv ℂ m G 0 (fun i => coordV D (f i))) := by
    rintro m rfl; exact h
  refine Bd.sum hB _ _ fun α hα => ?_
  have hα' : MvPolynomial.coeff α P ≠ 0 :=
    MvPolynomial.mem_support_iff.1 (MvPolynomial.support_map_subset _ _ hα)
  have hdeg : Multiset.card α.toMultiset = n := by
    have h1 := hP hα'
    rw [Finsupp.card_toMultiset]
    rw [← h1, Finsupp.weight_apply]
    simp only [Pi.one_apply, smul_eq_mul, mul_one]
    rfl
  have hne : (α.prod fun _ n => (n.factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [taylor, mul_assoc, mul_div_cancel₀ _ hne, MvPolynomial.coeff_map]
  have := (Bd.intCast (lam := lam) (MvPolynomial.coeff α P)).mul (h' _ hdeg
    (fun i => α.toMultiset.toList.get ⟨i, by simpa using i.2⟩))
  rw [one_mul] at this
  exact this
end
end GlobalTheory.NormSum.Term
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
namespace GlobalTheory.NormSum.Term
section
variable {p : ℕ} [Fact p.Prime] {lam : Qbar →+* ℂ_[p]}
theorem bd_coord (D : D7) {a d n : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (T : Tor D) (hT : ∀ τ x, T.emb τ x = embT D τ x)
    (Y : Set (Matrix (Fin d) (Fin a) D.host.E))
    (hL : ∀ k : GL3Theta.Idx D a d, ∃ (m : ℕ) (c : Fin m → Qbar) (y : Fin m → Matrix (Fin d) (Fin a) D.host.E),
        (∀ i, y i ∈ Y) ∧ (∀ i, ‖lam (c i)‖ ≤ A) ∧
        coordV D k = ∑ i, (c i : ℂ) • (fun τ s t => embT D τ (y i s t) : VC D a d))
    (φ : ContinuousMultilinearMap ℂ (fun _ : Fin n => VC D a d) ℂ)
    (h : ∀ y : Fin n → Matrix (Fin d) (Fin a) D.host.E, (∀ i, y i ∈ Y) → Bd lam B (φ fun i => embV D T (y i)))
    (f : Fin n → GL3Theta.Idx D a d) : Bd lam (A ^ n * B) (φ fun i => coordV D (f i)) := by
  choose m c y hy hc he using hL
  have h1 : (fun i => coordV D (f i)) = fun i => ∑ j, (c (f i) j : ℂ) • embV D T (y (f i) j) := by
    funext i
    rw [he]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    funext τ s t
    simp [embV, hT]
  rw [h1, φ.map_sum]
  refine Bd.sum (by positivity) _ _ fun r _ => ?_
  rw [φ.map_smul_univ, smul_eq_mul]
  exact (Bd.prod_coe (fun i => c (f i) (r i)) fun i => hc _ _).mul (h _ fun i => hy _ _)
end
end GlobalTheory.NormSum.Term
end
end
section
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
namespace GlobalTheory.ProductJets
section
variable {p : ℕ} [Fact p.Prime] {lam : Qbar →+* ℂ_[p]}
theorem algLe_iteratedFDeriv_prod {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {r : ℕ}
    (l : Fin r → V →L[ℂ] ℂ) {A : ℝ} (n : ℕ) :
    ∀ (g : Fin r → ℂ → ℂ) (t : Fin r → ℝ), (∀ j, Differentiable ℂ (g j)) →
      (∀ j k, AlgLe lam (iteratedDeriv k (g j) 0) (t j * A ^ k)) → 0 ≤ A →
      ∀ v : Fin n → V, (∀ i j, AlgLe lam (l j (v i)) 1) →
      AlgLe lam (iteratedFDeriv ℂ n (fun z => ∏ j, g j (l j z)) 0 v) ((∏ j, t j) * A ^ n) := by
  have hcd : ∀ (g : Fin r → ℂ → ℂ), (∀ j, Differentiable ℂ (g j)) → ∀ m : WithTop ℕ∞,
      ContDiff ℂ m (fun z => ∏ j, g j (l j z)) := fun g hg m =>
    contDiff_prod fun j _ => ((hg j).contDiff).comp (l j).contDiff
  induction n with
  | zero =>
    intro g t hg ht hA v hv
    simp only [iteratedFDeriv_zero_apply, map_zero, pow_zero, mul_one]
    exact AlgLe.prod _ fun j _ => by simpa using ht j 0
  | succ n ih =>
    intro g t hg ht hA v hv
    have hg' : ∀ j i, Differentiable ℂ (Function.update g j (deriv (g j)) i) := by
      intro j i
      by_cases h : i = j
      · subst h; simpa using (hg i).deriv
      · simpa [h] using hg i
    have hfd : (fun y => fderiv ℂ (fun z => ∏ j, g j (l j z)) y (v (Fin.last n))) =
        fun y => ∑ j, l j (v (Fin.last n)) • ∏ i, Function.update g j (deriv (g j)) i (l i y) := by
      funext y
      have h1 : ∀ j ∈ Finset.univ, HasFDerivAt (fun z => g j (l j z)) (deriv (g j) (l j y) • l j) y :=
        fun j _ => ((hg j) (l j y)).hasDerivAt.comp_hasFDerivAt y (l j).hasFDerivAt
      rw [(HasFDerivAt.finsetProd h1).fderiv, ContinuousLinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h0 : ∏ i ∈ Finset.univ.erase j, Function.update g j (deriv (g j)) i (l i y) =
          ∏ i ∈ Finset.univ.erase j, g i (l i y) :=
        Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self, h0]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    rw [iteratedFDeriv_succ_apply_right,
      ← iteratedFDeriv_clm_apply_const_apply (n := n) ((hcd g hg (n + 1)).fderiv_right le_rfl) le_rfl,
      hfd, iteratedFDeriv_fun_sum_apply fun j _ => ((hcd _ (hg' j) n).const_smul _).contDiffAt,
      ContinuousMultilinearMap.sum_apply]
    have ht0 : ∀ j, 0 ≤ t j := fun j => by simpa using (ht j 0).nonneg
    refine AlgLe.sum _ (mul_nonneg (Finset.prod_nonneg fun j _ => ht0 j) (pow_nonneg hA _)) fun j _ => ?_
    rw [iteratedFDeriv_const_smul_apply' (hcd _ (hg' j) n).contDiffAt, ContinuousMultilinearMap.smul_apply,
      smul_eq_mul]
    have h2 := ih _ (Function.update t j (t j * A)) (hg' j) (by
      intro i k
      by_cases h : i = j
      · subst h
        simp only [Function.update_self]
        rw [← iteratedDeriv_succ', mul_assoc, ← pow_succ']
        exact ht i (k + 1)
      · simpa [h] using ht i k) hA (Fin.init v) fun i j => hv _ j
    have h3 := (hv (Fin.last n) j).mul h2
    convert h3 using 1
    rw [Finset.prod_update_of_mem (Finset.mem_univ j), ← Finset.mul_prod_erase _ t (Finset.mem_univ j),
      Finset.sdiff_singleton_eq_erase]
    ring
end
end GlobalTheory.ProductJets
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
namespace GlobalTheory.TorsionHeight
theorem eq_one_of_pow_eq {a : ℝ} (ha : 0 < a) {m n : ℕ} (hmn : m < n) (h : a ^ m = a ^ n) : a = 1 := by
  by_contra hne
  exact hmn.ne (pow_right_injective₀ ha hne h)
end GlobalTheory.TorsionHeight
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
namespace GlobalTheory.TorsionHeight
theorem mu_add (D : D7) (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p)
    (hg : GL3Theta.At D cc δ g) (v ω : ℂ) (hv : InRationalLattice g.abelian₂ v) (hω : ω ∈ g.abelian₂) : mu g (v + ω) = mu g v := by
  obtain ⟨hlat, -⟩ := setup D p cc δ g hg
  by_cases hv0 : v ∈ g.abelian₂
  · rw [mu, mu, if_pos (add_mem hv0 hω), if_pos hv0]
  · have h1 : v + ω ∉ g.abelian₂ := fun h => hv0 (by simpa using sub_mem h hω)
    rw [mu, mu, if_neg h1, if_neg hv0, GlobalTheory.ThetaTransl.cval_norm_periodic D p cc δ g hg v ω hv hω]
    congr 3
    rw [xAt, xAt, hlat.wpF_add_of_mem hω]
end GlobalTheory.TorsionHeight
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
namespace GlobalTheory.TorsionHeight
theorem mu_double (D : D7) (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p)
    (hg : GL3Theta.At D cc δ g) (v : ℂ) (hv : InRationalLattice g.abelian₂ v) (hv0 : v ∉ g.abelian₂) (h2v : 2 * v ∉ g.abelian₂) :
    ‖GlobalTheory.ThetaTransl.cval g (2 * v)‖ ^ 2 * max 1 ‖xAt g (2 * v)‖ =
      (‖GlobalTheory.ThetaTransl.cval g v‖ ^ 2 * max 1 ‖xAt g v‖) ^ 4 := by
  obtain ⟨hlat, h2, h3, hdisc, hwp, hU, hok⟩ := setup D p cc δ g hg
  obtain ⟨ι, hι⟩ := GlobalTheory.PadicComplexIso.exists_ringEquiv_extending p g.lam
  have hv2 := lattice_torsion_two_mul hv
  obtain ⟨hP, hD⟩ := hwp v hv hv0
  obtain ⟨hP2, -⟩ := hwp (2 * v) hv2 h2v
  have hdup := GlobalTheory.T.translate_modifiedSigma_two_mul_at_zero g.abelian₂ hlat v hv0
  have hsq := GlobalTheory.ThetaPar.ModelPoint.wpD_sq hlat hv0
  have hdbl := dbl_complex hlat hv0 h2v
  obtain ⟨hε, -⟩ := GlobalTheory.EvenTheta.DatumBasic.datum_basic p g hok hlat h2 h3 hdisc
  obtain ⟨⟨ha1, ha2, ha3, ha4, ha6, hΔ⟩, -⟩ := hok
  have key := GlobalTheory.T.duplicationFormula_maxNorm_eq_cp_unitDiscriminant p g.W ha1 ha2 ha3 ha4 ha6 hΔ (xAt g v)
  set ε : ℂ_[p] := ((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) with hεdef
  have hA : lamC g.lam (-(g2 g.abelian₂) / 4) = -(ι (g2 g.abelian₂)) / 4 := by
    rw [GlobalTheory.ThetaPar.ModelPoint.lamC_neg_div_four _ h2, lamC_eq hι h2]
  have hB : lamC g.lam (-(g3 g.abelian₂) / 4) = -(ι (g3 g.abelian₂)) / 4 := by
    rw [GlobalTheory.ThetaPar.ModelPoint.lamC_neg_div_four _ h3, lamC_eq hι h3]
  obtain ⟨hψ, hφ⟩ := model_polys g (ι (g2 g.abelian₂)) (ι (g3 g.abelian₂)) (ι (wpF g.abelian₂ v)) hA hB
  have hx : xAt g v = ε ^ 2 * (ι (wpF g.abelian₂ v) - g.C.r) := by
    rw [xAt, lamC_eq hι hP]
  have hx2 : xAt g (2 * v) = ε ^ 2 * (ι (wpF g.abelian₂ (2 * v)) - g.C.r) := by
    rw [xAt, lamC_eq hι hP2]
  have hc : GlobalTheory.ThetaTransl.cval g v = ι (U1 g.abelian₂ v (sgStar g.abelian₂) 0) := by
    rw [GlobalTheory.ThetaTransl.cval, lamC_eq hι (hU v hv)]
  have hc2 : GlobalTheory.ThetaTransl.cval g (2 * v) = -(ι (wpD g.abelian₂ v)) * ι (U1 g.abelian₂ v (sgStar g.abelian₂) 0) ^ 4 := by
    rw [GlobalTheory.ThetaTransl.cval, lamC_eq hι (hU _ hv2), hdup, map_mul, map_neg, map_pow]
  have hsqι := congrArg ι hsq
  have hdblι := congrArg ι hdbl
  simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, map_div₀] at hsqι hdblι
  rw [← hx] at hψ hφ
  set P := ι (wpF g.abelian₂ v)
  set P₂ := ι (wpF g.abelian₂ (2 * v))
  set Q := ι (wpD g.abelian₂ v)
  set c := ι (U1 g.abelian₂ v (sgStar g.abelian₂) 0)
  set A := ι (g2 g.abelian₂)
  set B := ι (g3 g.abelian₂)
  set x := xAt g v
  set ψ := 4 * x ^ 3 + g.W.b₂ * x ^ 2 + 2 * g.W.b₄ * x + g.W.b₆
  set φ := x ^ 4 - g.W.b₄ * x ^ 2 - 2 * g.W.b₆ * x - g.W.b₈
  have hxψ : xAt g (2 * v) * ψ = φ := by
    rw [hx2, hψ, hφ]
    linear_combination ε ^ 8 * hdblι
  have hQ : ‖Q‖ ^ 2 = ‖ψ‖ := by
    rw [hψ, norm_mul, norm_pow, hε, one_pow, one_mul, ← norm_pow, hsqι]
  rw [hc2, hc, norm_mul, norm_neg, norm_pow, mul_pow, ← pow_mul, hQ, mul_pow (‖c‖ ^ 2), ← pow_mul, ← key]
  have e1 : ‖ψ‖ * max 1 ‖xAt g (2 * v)‖ = max ‖φ‖ ‖ψ‖ := by
    rw [mul_max_of_nonneg _ _ (norm_nonneg _), mul_one, ← norm_mul, mul_comm ψ, hxψ, max_comm]
  calc ‖ψ‖ * ‖c‖ ^ (4 * 2) * max 1 ‖xAt g (2 * v)‖ = ‖c‖ ^ (4 * 2) * (‖ψ‖ * max 1 ‖xAt g (2 * v)‖) := by ring
    _ = _ := by rw [e1]
end GlobalTheory.TorsionHeight
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
namespace GlobalTheory.TorsionHeight
theorem mu_two_tors (D : D7) (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p)
    (hg : GL3Theta.At D cc δ g) (v : ℂ) (hv : InRationalLattice g.abelian₂ v) (hv0 : v ∉ g.abelian₂) (h2v : 2 * v ∈ g.abelian₂) :
    (‖GlobalTheory.ThetaTransl.cval g v‖ ^ 2 * max 1 ‖xAt g v‖) ^ 4 = 1 := by
  obtain ⟨hlat, h2, h3, hdisc, hwp, hU, hok⟩ := setup D p cc δ g hg
  obtain ⟨ι, hι⟩ := GlobalTheory.PadicComplexIso.exists_ringEquiv_extending p g.lam
  obtain ⟨hP, hD⟩ := hwp v hv hv0
  have hdup := GlobalTheory.T.translate_modifiedSigma_two_mul_at_zero g.abelian₂ hlat v hv0
  have hsq := GlobalTheory.ThetaPar.ModelPoint.wpD_sq hlat hv0
  have h8 := GlobalTheory.T.latticeTranslate_halfPeriod_sigmaStar_pow_eight_mul_eq_one g.abelian₂ hlat v hv0 h2v
  have h0 : U1 g.abelian₂ (2 * v) (sgStar g.abelian₂) 0 = 0 := by
    rw [hlat.sg_law h2v 0, (hlat.sg_eq_zero 0).2 (zero_mem _), mul_zero]
  have hD0 : wpD g.abelian₂ v = 0 := by
    rw [h0] at hdup
    have hne := pow_ne_zero 4 (sigmaStarTranslate_zero_ne_zero_off_lattice hlat hv0)
    have : wpD g.abelian₂ v * U1 g.abelian₂ v (sgStar g.abelian₂) 0 ^ 4 = 0 := by linear_combination hdup
    exact (mul_eq_zero.1 this).resolve_right hne
  have hf : 4 * wpF g.abelian₂ v ^ 3 - g2 g.abelian₂ * wpF g.abelian₂ v - g3 g.abelian₂ = 0 := by
    rw [← hsq, hD0]; ring
  obtain ⟨hε, -⟩ := GlobalTheory.EvenTheta.DatumBasic.datum_basic p g hok hlat h2 h3 hdisc
  obtain ⟨⟨ha1, ha2, ha3, ha4, ha6, hΔ⟩, -⟩ := hok
  have key := GlobalTheory.T.duplicationFormula_maxNorm_eq_cp_unitDiscriminant p g.W ha1 ha2 ha3 ha4 ha6 hΔ (xAt g v)
  set ε : ℂ_[p] := ((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) with hεdef
  have hA : lamC g.lam (-(g2 g.abelian₂) / 4) = -(ι (g2 g.abelian₂)) / 4 := by
    rw [GlobalTheory.ThetaPar.ModelPoint.lamC_neg_div_four _ h2, lamC_eq hι h2]
  have hB : lamC g.lam (-(g3 g.abelian₂) / 4) = -(ι (g3 g.abelian₂)) / 4 := by
    rw [GlobalTheory.ThetaPar.ModelPoint.lamC_neg_div_four _ h3, lamC_eq hι h3]
  obtain ⟨hψ, hφ⟩ := model_polys g (ι (g2 g.abelian₂)) (ι (g3 g.abelian₂)) (ι (wpF g.abelian₂ v)) hA hB
  have hx : xAt g v = ε ^ 2 * (ι (wpF g.abelian₂ v) - g.C.r) := by
    rw [xAt, lamC_eq hι hP]
  have hc : GlobalTheory.ThetaTransl.cval g v = ι (U1 g.abelian₂ v (sgStar g.abelian₂) 0) := by
    rw [GlobalTheory.ThetaTransl.cval, lamC_eq hι (hU v hv)]
  have hfι := congrArg ι hf
  have h8ι := congrArg ι h8
  simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, map_div₀, map_zero, map_one] at hfι h8ι
  rw [← hx] at hψ hφ
  rw [hfι, mul_zero] at hψ
  rw [hfι, mul_zero, sub_zero] at hφ
  rw [hψ, norm_zero, max_eq_left (norm_nonneg _), hφ] at key
  rw [hc, mul_pow, ← pow_mul, ← key, norm_mul, norm_pow, hε, one_pow, one_mul, ← norm_pow, ← norm_mul, h8ι,
    norm_one]
end GlobalTheory.TorsionHeight
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
namespace GlobalTheory.TorsionHeight
theorem mu_two (D : D7) (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p)
    (hg : GL3Theta.At D cc δ g) (v : ℂ) (hv : InRationalLattice g.abelian₂ v) : mu g (2 * v) = mu g v ^ 4 := by
  by_cases hv0 : v ∈ g.abelian₂
  · have h2 : 2 * v ∈ g.abelian₂ := by rw [two_mul]; exact add_mem hv0 hv0
    rw [mu, mu, if_pos h2, if_pos hv0, one_pow]
  by_cases h2v : 2 * v ∈ g.abelian₂
  · rw [mu, mu, if_pos h2v, if_neg hv0, mu_two_tors D p cc δ g hg v hv hv0 h2v]
  · rw [mu, mu, if_neg h2v, if_neg hv0, mu_double D p cc δ g hg v hv hv0 h2v]
end GlobalTheory.TorsionHeight
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
namespace GlobalTheory.TorsionHeight
theorem mu_pow_two (D : D7) (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p)
    (hg : GL3Theta.At D cc δ g) (v : ℂ) (hv : InRationalLattice g.abelian₂ v) (k : ℕ) :
    mu g ((2 : ℂ) ^ k * v) = mu g v ^ (4 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : InRationalLattice g.abelian₂ ((2 : ℂ) ^ k * v) := by
      obtain ⟨m, hm, hmv⟩ := hv
      refine ⟨m, hm, ?_⟩
      rw [show (m : ℂ) * ((2 : ℂ) ^ k * v) = ((2 ^ k : ℕ) : ℤ) • ((m : ℂ) * v) by push_cast; ring]
      exact zsmul_mem hmv _
    rw [pow_succ, mul_comm ((2 : ℂ) ^ k) 2, mul_assoc, mu_two D p cc δ g hg _ hk, ih, ← pow_mul, pow_succ]
end GlobalTheory.TorsionHeight
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
namespace GlobalTheory.TorsionHeight
theorem height_one : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p),
    GL3Theta.At D cc δ g → ∀ v : ℂ, InRationalLattice g.abelian₂ v → v ∉ g.abelian₂ →
      ‖GlobalTheory.ThetaTransl.cval g v‖ ^ 2 * max 1 ‖xAt g v‖ = 1 := by
  intro D p _ cc δ g hg v hv hv0
  obtain ⟨m, hm, hmv⟩ := hv
  have hv' : InRationalLattice g.abelian₂ v := ⟨m, hm, hmv⟩
  haveI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (2 : ZMod m) ^ k)
  have step : ∀ a b : ℕ, a < b → (2 : ZMod m) ^ a = (2 : ZMod m) ^ b → mu g v = 1 := by
    intro a b hlt hpow
    have hdvd : (m : ℤ) ∣ 2 ^ b - 2 ^ a := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hpow, sub_self]
    obtain ⟨c, hc⟩ := hdvd
    have hmem : (2 : ℂ) ^ b * v = (2 : ℂ) ^ a * v + c • ((m : ℂ) * v) := by
      have hc' : ((2 : ℂ) ^ b - 2 ^ a) = (m : ℂ) * c := by exact_mod_cast hc
      rw [zsmul_eq_mul]
      linear_combination v * hc'
    have hva : InRationalLattice g.abelian₂ ((2 : ℂ) ^ a * v) := by
      refine ⟨m, hm, ?_⟩
      rw [show (m : ℂ) * ((2 : ℂ) ^ a * v) = ((2 ^ a : ℕ) : ℤ) • ((m : ℂ) * v) by push_cast; ring]
      exact zsmul_mem hmv _
    have h1 := mu_add D p cc δ g hg _ _ hva (zsmul_mem hmv c)
    rw [← hmem, mu_pow_two D p cc δ g hg v hv', mu_pow_two D p cc δ g hg v hv'] at h1
    exact eq_one_of_pow_eq (mu_pos D p cc δ g hg v hv')
      (Nat.pow_lt_pow_right (by norm_num) hlt) h1.symm
  have h : mu g v = 1 := by
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact step a b hlt he
    · exact step b a hlt he.symm
  rwa [mu, if_neg hv0] at h
end GlobalTheory.TorsionHeight
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.torsionPoint_localHeight_eq_one : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p), GL3Theta.At D cc δ g → ∀ v : ℂ, InRationalLattice g.abelian₂ v → v ∉ g.abelian₂ → ‖GlobalTheory.ThetaTransl.cval g v‖ ^ 2 * max 1 ‖xAt g v‖ = 1 := by
  first | exact @GlobalTheory.TorsionHeight.height_one | exact GlobalTheory.TorsionHeight.height_one | (intros; apply GlobalTheory.TorsionHeight.height_one <;> assumption)
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
namespace GlobalTheory.PullBackSplit
open GlobalTheory.EvenTheta
theorem pull_back_split : ∀ (D : D7), Inp D → ∀ (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p), GL3Theta.At D cc δ g → ∀ t0, GL3Theta.IsTwoTorsionPointUnkilled D g.abelian₂ t0 → ∀ (y : ℂ) (N : ℕ), 0 < N → (N : ℂ) * y ∈ g.abelian₂ → p ∣ N → SplitIn D p → ∃ h : PowerSeries ℂ_[p], (∀ n, ‖PowerSeries.coeff n h‖ ≤ 1) ∧ g.atU (fun z => U1 g.abelian₂ y (GL3Theta.th0 g.abelian₂ t0) ((N : ℂ) * z)) = h * g.atU (fun z => GL3Theta.th0 g.abelian₂ t0 ((N : ℂ) * z)) := by
  intro D hI p _ cc δ g hg t0 ht0 y N hN hNy _ hsp
  have hθ := intSer_iff.1 ((GlobalTheory.ThetaParam.theta_param_integral D hI p cc δ g hg t0 ht0).2 hsp).1
  have hx0 := norm_padicWeierstrassModelAbscissa_twoTorsion_le_one D p cc δ g hg t0 ht0
  have hht := GlobalTheory.T.torsionPoint_localHeight_eq_one D p cc δ g hg
  obtain ⟨hcc, -, hδ, hΛ, hok⟩ := hg
  have hcrv : Crv D cc δ := ⟨hcc, hδ⟩
  have hG := (GlobalTheory.InducedType.induced_type D).1
  obtain ⟨hlat, -, hdisc, -, hst⟩ := GlobalTheory.CurveLattice.lattice_of_curve D hG cc δ hcrv
  obtain ⟨⟨-, h2, h3⟩, hwp⟩ := (GlobalTheory.CurveAlgebraic.integral_j_and_algebraic_data D hG).2 cc δ hcrv
  have huse := (GlobalTheory.ThetaConj.cmTheta_taylorCoeff_algebraic_and_conjugate D cc δ hcrv).1
  simp only [tor0] at h2 h3
  rw [← hΛ] at hlat hdisc hst h2 h3 hwp huse
  have hlat' : IsLat g.abelian₂ := hlat
  have halg : ∀ x, InRationalLattice g.abelian₂ x → AlgEnt (U1 g.abelian₂ x (sgStar g.abelian₂)) := fun x hx => ⟨by
    have := hlat'.differentiable
    unfold U1
    fun_prop, huse x hx⟩
  have ht0n : t0 ∉ g.abelian₂ := GlobalTheory.PositiveMeans.not_mem_lattice_of_isCMTorsionBasePoint ht0 hst
  have ht2 : ((2 : ℕ) : ℂ) * t0 ∈ g.abelian₂ := by exact_mod_cast ht0.1
  have hq0 : InRationalLattice g.abelian₂ t0 := ⟨2, two_pos, ht2⟩
  have hT := GlobalTheory.EvenThetaTorsion.algebraicTaylor_torsionTranslate_evenTheta_alt g.abelian₂ hlat' halg t0 ht0n ht0.1
  have hth := GlobalTheory.EvenTheta.evenThetaTwoTorsion_basic_properties g.abelian₂ hlat' t0 ht0n ht0.1
  have hAy : AlgEnt (U1 g.abelian₂ y (GL3Theta.th0 g.abelian₂ t0)) := (hT y ⟨N, hN, hNy⟩).1
  have hA0 : AlgEnt (GL3Theta.th0 g.abelian₂ t0) := by
    have h0 := (hT 0 (rational_lattice_point_zero _)).1
    rwa [thetaTranslation_zero] at h0
  have hσ : AlgEnt (sgStar g.abelian₂) := by
    have h0 := halg 0 (rational_lattice_point_zero _)
    rwa [thetaTranslation_zero] at h0
  have hSR := GlobalTheory.EvenTheta.SerRing.series_ring_laws p
  have hTr := GlobalTheory.SerTransport.transport p g
  obtain ⟨hε, hw, hw0, hE, hσU⟩ := GlobalTheory.EvenTheta.DatumBasic.datum_basic p g hok hlat' h2 h3 hdisc
  have hd := fun v hv hq => GlobalTheory.EvenTheta.Param.sqTh_atU p g hok.2.1 hlat' h2 h3 hσ v hv (hwp v hq hv).1
  set E := ePhi1 g.lam g.abelian₂ g.C g.wq with hEdef

  have hE2 : IntSer (E ^ 2) := by
    have hf2 : g.atU (GL3Theta.th0 g.abelian₂ t0) ^ 2 = E ^ 2 * lineSer g.wq⁻¹ (xAt g t0) := by
      rw [← (atU_sq g hA0).2, ← (hd t0 ht0n hq0).2]
      exact congrArg _ (funext hth.2.2.2.1)
    have h0 : PowerSeries.constantCoeff (lineSer g.wq⁻¹ (xAt g t0)) = 1 := by
      simp only [lineSer, map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X, hw0]; simp
    have := hθ.sq.mul (((int_line hw).2 hx0).inv (by rw [h0, norm_one]))
    rwa [hf2, mul_assoc, PowerSeries.mul_inv_cancel _ (by rw [h0]; exact one_ne_zero), mul_one] at this

  obtain ⟨h, hh, hh0, -, htr⟩ := hTr.2.2.2 hok (N : ℂ) (natCast_mem _ N)
  obtain ⟨m, hm, hm0, -, hmr⟩ := hTr.2.2.2 hok (-1 : ℂ) (neg_mem (one_mem _))
  have hhint : IntSer h := by
    refine intSer_iff.1 (hh ▸ int_mulBy_of_closure g hok (subset_closure ⟨N, ?_⟩))
    rw [lamC_coe _ (natCast_mem _ N)]
    exact (map_natCast g.lam N).symm
  have hmint : IntSer m := intSer_iff.1 (hm ▸ int_mulBy_of_closure g hok (by
    rw [lamC_neg_one]; exact neg_one_mem_closure))
  obtain ⟨hF, -⟩ := htr _ hAy
  obtain ⟨hTa, hTe⟩ := htr _ hA0
  set A := U1 g.abelian₂ y (GL3Theta.th0 g.abelian₂ t0) with hA
  set T := g.atU (fun z => GL3Theta.th0 g.abelian₂ t0 ((N : ℂ) * z)) with hTdef
  have hTint : IntSer T := by rw [hTe]; exact hSR.2.2.2.2.2.1 _ h 1 hθ hhint hh0
  have hT0 : PowerSeries.constantCoeff T = 1 := by
    rw [hTdef, (hTr.2.2.1 _ hTa).2, mul_zero, hth.2.1, lamC_one]
  have hTi : T⁻¹ * T = 1 := PowerSeries.inv_mul_cancel _ (by rw [hT0]; exact one_ne_zero)
  have hTinv := hTint.inv (by rw [hT0, norm_one])
  set F := g.atU (fun z => A ((N : ℂ) * z)) with hFdef
  suffices hFint : IntSer F from ⟨F * T⁻¹, hFint.mul hTinv, by rw [mul_assoc, hTi, mul_one]⟩

  have hFb : BddSer F := by
    obtain ⟨h1, h2'⟩ := atU_mul g hF hTa
    obtain ⟨B, hB, hBe⟩ := GlobalTheory.T.thetaOrder_parameterSeries_bounded p g hok hlat' h2 h3 hdisc hσ t0 ht0n (hwp t0 hq0 ht0n).1 (2 * N ^ 2) _ h1
      (GlobalTheory.T.thetaTranslateProduct_sigmaStarPow_lattice_law g.abelian₂ hlat' t0 ht0.1 y N hNy)
    rw [h2', pow_mul] at hBe
    have := ((IntSer.pow hE2 (N ^ 2)).bdd.mul hB).mul hTinv.bdd
    rwa [← hBe, mul_assoc, mul_comm T, hTi, mul_one] at this

  have hAm := (hmr _ hAy).1
  have hG2 : IntSer (g.atU (fun w => A w * A (-1 * w))) := by
    set c := U1 g.abelian₂ t0 (sgStar g.abelian₂) 0 with hc
    have hcQ : c ∈ Qbar := (hTr.2.2.1 _ (halg t0 hq0)).1
    have hcn : ‖lamC g.lam c‖ = 1 := by
      have := hht t0 hq0 ht0n
      rw [max_eq_left hx0, mul_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    have hr := GlobalTheory.ThetaParam.cocy_root ⟨t0, (hlat'.sg_eq_zero t0).not.2 ht0n⟩
      (fun ω hω => hlat'.sg_law hω) hNy ht2
    have hm' : 0 < N * 2 * 2 := by positivity
    set κ := c⁻¹ * GlobalTheory.ThetaParam.cocy g.abelian₂ y t0 with hκ
    have hκQ : κ ∈ Qbar := mul_mem (inv_mem hcQ) (GlobalTheory.ThetaParam.root_mem hm' hr)
    have hκn : ‖lamC g.lam κ‖ = 1 := by
      rw [hκ, lamC_mul _ (inv_mem hcQ) (GlobalTheory.ThetaParam.root_mem hm' hr), norm_mul,
        GlobalTheory.ThetaParam.norm_lamC_inv _ hcQ hcn, GlobalTheory.ThetaParam.norm_lamC_root _ hm' hr, one_mul]
    have hU : ∀ z, A z = κ * U1 g.abelian₂ (y + t0) (sgStar g.abelian₂) z := by
      intro z
      have hth' : GL3Theta.th0 g.abelian₂ t0 = fun z => c⁻¹ * U1 g.abelian₂ t0 (sgStar g.abelian₂) z := by
        funext z
        rw [GL3Theta.th0, div_eq_inv_mul]
      rw [hA, hth', GlobalTheory.ThetaParam.thetaTranslation_const_mul]
      beta_reduce
      rw [GlobalTheory.ThetaParam.thetaTranslation_comp_eq_cocycle_mul, hκ, mul_assoc]
    have hqv : InRationalLattice g.abelian₂ (y + t0) := by
      refine ⟨N * 2, by positivity, ?_⟩
      have := add_mem (nsmul_mem hNy 2) (nsmul_mem ht2 N)
      convert this using 1
      simp only [nsmul_eq_mul]
      push_cast
      ring
    by_cases hv : y + t0 ∈ g.abelian₂
    · have e : (fun w => A w * A (-1 * w)) = fun w => ((-1) * (κ * κ)) * sgStar g.abelian₂ w ^ 2 := by
        funext w
        rw [hU, hU, hlat'.sg_law hv, hlat'.sg_law hv, neg_one_mul, hlat'.sg_neg]
        split_ifs <;> ring
      have hq := mul_mem (neg_mem (one_mem Qbar)) (mul_mem hκQ hκQ)
      rw [e, (atU_smul g hq (atU_sq g hσ).1).2, (atU_sq g hσ).2, hσU, mul_pow]
      refine (int_C ?_).mul (((int_C hε.le).mul int_X).sq.mul hE2)
      rw [lamC_mul _ (neg_mem (one_mem Qbar)) (mul_mem hκQ hκQ), lamC_mul _ hκQ hκQ, lamC_neg_one]
      simp [hκn]
    · set s := U1 g.abelian₂ (y + t0) (sgStar g.abelian₂) 0 with hs
      have hsQ : s ∈ Qbar := (hTr.2.2.1 _ (halg _ hqv)).1
      have e : (fun w => A w * A (-1 * w)) = fun w => ((κ * s) * (κ * s)) * sqTh g.abelian₂ (y + t0) w := by
        funext w
        have e1 := hlat'.sqTh_mul hv w
        have e2 := translate_sigma_star_neg hlat' (y + t0) 0
        rw [neg_zero] at e2
        rw [hU, hU, neg_one_mul, translate_sigma_star_neg hlat']
        linear_combination κ ^ 2 * e1 - κ ^ 2 * s * sqTh g.abelian₂ (y + t0) w * e2
      have hq := mul_mem hκQ hsQ
      have hh1 := hht _ hqv hv
      have hn : ‖lamC g.lam ((κ * s) * (κ * s))‖ = ‖GlobalTheory.ThetaTransl.cval g (y + t0)‖ ^ 2 := by
        rw [lamC_mul _ hq hq, lamC_mul _ hκQ hsQ, norm_mul, norm_mul, hκn, one_mul, _root_.sq]; rfl
      rw [e, (atU_smul g (mul_mem hq hq) (hd _ hv hqv).1).2, (hd _ hv hqv).2, mul_left_comm, lineSer, mul_sub,
        ← mul_assoc (PowerSeries.C _), ← map_mul]
      have hp := pow_nonneg (norm_nonneg (GlobalTheory.ThetaTransl.cval g (y + t0))) 2
      refine hE2.mul (((int_C ?_).mul hw).sub ((int_C ?_).mul int_X.sq))
      · rw [hn]
        nlinarith [le_max_left 1 ‖xAt g (y + t0)‖]
      · rw [norm_mul, hn]
        nlinarith [le_max_right 1 ‖xAt g (y + t0)‖]
  obtain ⟨hF', hF'e⟩ := hmr _ hF
  refine int_of_mul_reflect hFb hmint hm0 ?_ ?_
  · rw [← hF'e, ← (hmr _ hF').2, hFdef]
    congr 1
    funext z
    congr 1
    ring
  · have := hSR.2.2.2.2.2.1 _ h 1 hG2 hhint hh0
    rw [← (htr _ (atU_mul g hAy hAm).1).2] at this
    rw [← hF'e, hFdef, ← (atU_mul g hF hF').2]
    have e : (fun z : ℂ => A ((N : ℂ) * z) * A ((N : ℂ) * (-1 * z))) =
        fun z : ℂ => A ((N : ℂ) * z) * A (-1 * ((N : ℂ) * z)) := by
      funext z
      rw [mul_left_comm (N : ℂ)]
    rw [e]
    exact this
end GlobalTheory.PullBackSplit
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
namespace GlobalTheory.TorsionJets
open PowerSeries GlobalTheory.ThetaParam
variable {p : ℕ} [Fact p.Prime]
theorem jet_translate_le : ∀ (D : D7), Inp D → ∀ (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Crv D cc δ → Nat.Coprime (Ideal.absNorm cc) p → ∀ t0, GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0 → ∀ (y : ℂ) (Nn : ℕ), 0 < Nn → (Nn : ℂ) * y ∈ (lamOf D cc δ) → (p ∣ Nn → SplitIn D p) → ∀ n : ℕ, iteratedDeriv n (U1 (lamOf D cc δ) y (GL3Theta.th0 (lamOf D cc δ) t0)) 0 ∈ Qbar ∧ ‖lamC lam (iteratedDeriv n (U1 (lamOf D cc δ) y (GL3Theta.th0 (lamOf D cc δ) t0)) 0)‖ ≤ (‖(Nn : ℂ_[p])‖⁻¹) ^ n * (if p = D.host.d then (p : ℝ) ^ ((n : ℝ) / 4) else 1) := by
  intro D hI p hp lam cc δ hCrv hcop t0 hT y N hN hy hsp n
  have halg := deriv_translate_mem D hI cc δ hCrv t0 hT y N hN hy
  have halg0 : ∀ m, iteratedDeriv m (GL3Theta.th0 (lamOf D cc δ) t0) 0 ∈ Qbar := fun m =>
    (deriv_mem_iff _ m).2 ((hI.use1 cc δ hCrv).2.1 t0 hT m)
  refine ⟨halg n, ?_⟩
  obtain ⟨g, hAt, rfl, hu⟩ := GlobalTheory.GenusOneDatum.exists_genusOne_datum D hI.model p lam cc δ hCrv hcop
  have hL : g.abelian₂ = lamOf D cc δ := hAt.2.2.2.1
  have hOk := hAt.2.2.2.2
  rw [← hL] at hT hy halg halg0 ⊢
  have hex0 : constantCoeff g.ex = 0 := hOk.2.2.1
  have hex : HasSubst g.ex := HasSubst.of_constantCoeff_zero' hex0
  have hD := (GlobalTheory.IntDLog.int_dlog p g hOk).1
  obtain ⟨hodd, hsplit⟩ := theta_param_integral D hI p cc δ g hAt t0 hT
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have hfac : (1 : ℝ) ≤ (if p = D.host.d then (p : ℝ) ^ ((n : ℝ) / 4) else 1) := by
    split_ifs
    · exact Real.one_le_rpow hp1 (by positivity)
    · exact le_rfl
  by_cases hpN : p ∣ N
  · obtain ⟨h, hh, e⟩ := GlobalTheory.PullBackSplit.pull_back_split D hI p cc δ g hAt t0 hT y N hN hy hpN (hsp hpN)
    have h0 := (integral_iff _).1 (hsplit (hsp hpN)).1
    have hN1 : ‖(N : ℂ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
    have hN0 : 0 < ‖(N : ℂ_[p])‖ := norm_pos_iff.2 (by exact_mod_cast hN.ne')
    have key := norm_jet_atU_scale g hOk hu _ N n (halg n)
    rw [e, subst_mul hex] at key
    have hle := GlobalTheory.ExpJets.norm_jet_mul_le (subst g.ex h)
      (subst g.ex (g.atU fun z => GL3Theta.th0 g.abelian₂ t0 ((N : ℂ) * z))) n 1 zero_le_one fun i j _ => by
        refine mul_le_one₀ (hD h hh i) (norm_nonneg _) ?_
        rw [norm_jet_atU_scale g hOk hu _ N j (halg0 j), ← norm_jet_atU g hOk hu _ j (halg0 j)]
        exact mul_le_one₀ (pow_le_one₀ hN0.le hN1) (norm_nonneg _) (hD _ h0 j)
    rw [key] at hle
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hfac)
    rw [inv_pow, ← mul_one (_ ^ n)⁻¹, le_inv_mul_iff₀ (by positivity)]
    exact hle
  · have hc : Nat.Coprime N p := ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hpN).symm
    rw [norm_natCast_of_coprime hpN, inv_one, one_pow, one_mul, ← norm_jet_atU g hOk hu _ n (halg n)]
    by_cases hp2 : p = 2
    · exact (hD _ ((integral_iff _).1 ((hsplit (Or.inl hp2)).2 y N hc hy)) n).trans hfac
    have hf := (integral_iff _).1 ((hodd hp2).2 y N hc hy)
    obtain ⟨⟨-, hd, -, -⟩, -⟩ :=
      GlobalTheory.OddTheta.sgStar_laws g.abelian₂ (hL ▸ (GlobalTheory.CurveLattice.lattice_of_curve D hI.g1 cc δ hCrv).1)
    have he := constantCoeff_ePhi1 g hOk.2.1 hd
    set E := ePhi1 g.lam g.abelian₂ g.C g.wq with hE
    set f := E⁻¹ * g.atU (U1 g.abelian₂ y (GL3Theta.th0 g.abelian₂ t0)) with hfdef
    have hinv : E * E⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [he]; exact one_ne_zero)
    have hph : -g.ph = logOf E := by
      rw [GL3Theta.G1.ph, neg_neg]
      exact logMv_eq E he
    have hph0 : constantCoeff g.ph = 0 := by
      have := constantCoeff_logOf he
      rw [← hph] at this
      simpa using this
    have e : (subst g.ex (g.atU (U1 g.abelian₂ y (GL3Theta.th0 g.abelian₂ t0))) : PowerSeries ℂ_[p]) =
        expPS (-(subst g.ex g.ph)) * subst g.ex f := by
      have e1 : (-(subst g.ex g.ph) : PowerSeries ℂ_[p]) = subst g.ex (logOf E) := by
        rw [← hph, ← coe_substAlgHom hex, map_neg]
      rw [e1, ← subst_expPS hex0 (constantCoeff_logOf he), expPS_logOf E he, ← subst_mul hex,
        hfdef, ← mul_assoc, hinv, one_mul]
    obtain ⟨j1, -, j2, j3⟩ := hI.jets p cc δ g hAt hp2
    have hmain := fun (s : ℝ) (hs : 1 ≤ s) h2 =>
      GlobalTheory.ExpJets.norm_jet_exp_neg_mul_le p (subst g.ex g.ph) s hs
        (by rw [constantCoeff_subst' hex0, hph0]) j1 h2 (subst g.ex f) (hD f hf) n
    have hj : g.jetPh 2 = 2 * coeff 2 (subst g.ex g.ph : PowerSeries ℂ_[p]) := by
      simp [GL3Theta.G1.jetPh]
    rw [e]
    split_ifs with hd'
    · have := hmain ((p : ℝ) ^ ((1 : ℝ) / 4)) (Real.one_le_rpow hp1 (by positivity)) (by
        rw [← hj, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        convert j3 hd' using 2
        norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at this
      convert this using 2
      ring
    · have := hmain 1 le_rfl (by rw [← hj, one_pow]; exact j2 hd')
      rwa [one_pow] at this
end GlobalTheory.TorsionJets
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.torsionTranslate_theta_jets_denominator_bound : ∀ (D : D7), Inp D → ∀ (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Crv D cc δ → Nat.Coprime (Ideal.absNorm cc) p → ∀ t0, GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0 → ∀ (y : ℂ) (Nn : ℕ), 0 < Nn → (Nn : ℂ) * y ∈ (lamOf D cc δ) → (p ∣ Nn → SplitIn D p) → ∀ n : ℕ, iteratedDeriv n (U1 (lamOf D cc δ) y (GL3Theta.th0 (lamOf D cc δ) t0)) 0 ∈ Qbar ∧ ‖lamC lam (iteratedDeriv n (U1 (lamOf D cc δ) y (GL3Theta.th0 (lamOf D cc δ) t0)) 0)‖ ≤ (‖(Nn : ℂ_[p])‖⁻¹) ^ n * (if p = D.host.d then (p : ℝ) ^ ((n : ℝ) / 4) else 1) := by
  first | exact @GlobalTheory.TorsionJets.jet_translate_le | exact GlobalTheory.TorsionJets.jet_translate_le | (intros; apply GlobalTheory.TorsionJets.jet_translate_le <;> assumption)
end
section
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
namespace GlobalTheory.ProductJets
variable {D : D7}
theorem jets_translate_product : ∀ (D : D7), Inp D → ∀ (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Crv D cc δ → Nat.Coprime (Ideal.absNorm cc) p → ∀ t0, GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0 → ∀ (a d r : ℕ) (b : Fin r → Matrix (Fin d) (Fin a) D.host.E), OnB D b → LocBasis D p (YYl D (stdL D a) (stdL D d)) b → ∀ (s : VC D a d) (Nn : ℕ), 0 < Nn → Nn • s ∈ LaB D (tor0 D cc δ) b → (p ∣ Nn → SplitIn D p) → ∀ (n : ℕ) (y : Fin n → Matrix (Fin d) (Fin a) D.host.E), (∀ i, y i ∈ YYl D (stdL D a) (stdL D d)) → iteratedFDeriv ℂ n (U D (tor0 D cc δ) s (pullB D (tor0 D cc δ) b (GL3Theta.th0 (lamOf D cc δ) t0))) 0 (fun i => embV D (tor0 D cc δ) (y i)) ∈ Qbar ∧ ‖lamC lam (iteratedFDeriv ℂ n (U D (tor0 D cc δ) s (pullB D (tor0 D cc δ) b (GL3Theta.th0 (lamOf D cc δ) t0))) 0 (fun i => embV D (tor0 D cc δ) (y i)))‖ ≤ (‖(Nn : ℂ_[p])‖⁻¹) ^ n * (if p = D.host.d then (p : ℝ) ^ ((n : ℝ) / 4) else 1) := by
  intro D hI p _ lam cc δ hC hcop t0 ht0 a d r b hb hY s Nn hN hs hsp n y hy
  obtain ⟨w, hw, hsw⟩ := exists_coord_of_mem_LaB _ hs
  have hN0 : (Nn : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hs' : s = ∑ k, ((Nn : ℂ)⁻¹ * w k) • embV D (tor0 D cc δ) (b k) := by
    simp only [mul_smul, ← Finset.smul_sum, ← hsw]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hN0, one_smul]
  have hsg := (GlobalTheory.OddTheta.sgStar_laws _ (GlobalTheory.CurveLattice.lattice_of_curve D hI.g1 cc δ hC).1).1.1
  have hth : Differentiable ℂ (GL3Theta.th0 (lamOf D cc δ) t0) :=
    (differentiable_U1 _ _ hsg).div_const _
  set A : ℝ := ‖(Nn : ℂ_[p])‖⁻¹ * (if p = D.host.d then (p : ℝ) ^ ((1 : ℝ) / 4) else 1) with hA
  have hAk : ∀ k : ℕ, (‖(Nn : ℂ_[p])‖⁻¹) ^ k * (if p = D.host.d then (p : ℝ) ^ ((k : ℝ) / 4) else 1) =
      A ^ k := by
    intro k
    rw [hA, mul_pow]
    congr 1
    split_ifs
    · rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      congr 1
      ring
    · simp
  have hA0 : 0 ≤ A := by
    rw [hA]
    split_ifs <;> positivity
  rw [hs', U_pullB hI.g1.2 cc δ hb.1, hAk]
  have key := algLe_iteratedFDeriv_prod (lam := lam) (coordL (tor0 D cc δ) b) (A := A) n
    (fun j => U1 (lamOf D cc δ) ((Nn : ℂ)⁻¹ * w j) (GL3Theta.th0 (lamOf D cc δ) t0)) (fun _ => 1)
    (fun j => differentiable_U1 _ _ hth) (fun j k => by
      rw [one_mul, ← hAk]
      refine GlobalTheory.T.torsionTranslate_theta_jets_denominator_bound D hI p lam cc δ hC hcop t0 ht0 _ Nn hN ?_ hsp k
      rw [mul_inv_cancel_left₀ hN0]
      exact hw j) hA0 (fun i => embV D (tor0 D cc δ) (y i))
    fun i j => algLe_coord lam hI.g1 cc δ hb.1 hY (hy i) j
  simpa [AlgLe] using key
end GlobalTheory.ProductJets
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.jets_torsion_translates_cm_theta_product : ∀ (D : D7), Inp D → ∀ (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Crv D cc δ → Nat.Coprime (Ideal.absNorm cc) p → ∀ t0, GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0 → ∀ (a d r : ℕ) (b : Fin r → Matrix (Fin d) (Fin a) D.host.E), OnB D b → LocBasis D p (YYl D (stdL D a) (stdL D d)) b → ∀ (s : VC D a d) (Nn : ℕ), 0 < Nn → Nn • s ∈ LaB D (tor0 D cc δ) b → (p ∣ Nn → SplitIn D p) → ∀ (n : ℕ) (y : Fin n → Matrix (Fin d) (Fin a) D.host.E), (∀ i, y i ∈ YYl D (stdL D a) (stdL D d)) → iteratedFDeriv ℂ n (U D (tor0 D cc δ) s (pullB D (tor0 D cc δ) b (GL3Theta.th0 (lamOf D cc δ) t0))) 0 (fun i => embV D (tor0 D cc δ) (y i)) ∈ Qbar ∧ ‖lamC lam (iteratedFDeriv ℂ n (U D (tor0 D cc δ) s (pullB D (tor0 D cc δ) b (GL3Theta.th0 (lamOf D cc δ) t0))) 0 (fun i => embV D (tor0 D cc δ) (y i)))‖ ≤ (‖(Nn : ℂ_[p])‖⁻¹) ^ n * (if p = D.host.d then (p : ℝ) ^ ((n : ℝ) / 4) else 1) := by
  first | exact @GlobalTheory.ProductJets.jets_translate_product | exact GlobalTheory.ProductJets.jets_translate_product | (intros; apply GlobalTheory.ProductJets.jets_translate_product <;> assumption)
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
namespace GlobalTheory.NormSum.Term
theorem term_bound : ∀ (D : D7), Inp D → ∀ (S : Finset ℕ) (dl : ℕ → ℝ), Letters D S dl → ∀ (δ t0 : ℂ) (Q : ℕ), Crv D ⊤ δ → GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D ⊤ δ) t0 → GoodLevel D Q → ∀ (P : Pair D ⊤ δ t0 Q) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (g : GA D P.a) (g' k' : GA D P.d), k' ∈ intG D P.d → TrivAt D p (g : GL (Fin P.a) (AE D)) → TrivAt D p ((g' * k' : GA D P.d) : GL (Fin P.d) (AE D)) → ∀ T, P.term g g' T ∈ Qbar ∧ ‖lamC lam (P.term g g' T)‖ ≤ (p : ℝ) ^ (((P.a * ∑ τ, P.n τ : ℕ) : ℝ) * (dl p + (if p = D.host.d then 1 / 4 else 0) + (padicValNat p Q : ℝ)) + ((P.a * P.d : ℕ) : ℝ) * (padicValNat p Q : ℝ)) := by
  intro D hI S dl hL δ t0 Q hC ht hQ P p _ lam g g' k' hk hg hg' T
  obtain ⟨b, k, M, r, s, hb, hloc, hM, hMp, hs, hr, hF⟩ :=
    GlobalTheory.T.kernelAtPrime_eq_sum_torsionTranslates D hI δ t0 Q hC ht hQ.1 P p lam g g' k' hk hg hg'
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hQn := norm_natCast_inv p hQ.1.ne'
  have hN : ‖((M * Q : ℕ) : ℂ_[p])‖⁻¹ = (p : ℝ) ^ (padicValNat p Q : ℝ) := by
    rw [norm_natCast_inv p (Nat.mul_pos hM hQ.1).ne', padicValNat.mul hM.ne' hQ.1.ne',
      padicValNat.eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.1 hMp.symm), zero_add]
  have hsp : p ∣ M * Q → SplitIn D p := fun h =>
    hQ.2 p hp (hMp.symm.dvd_of_dvd_mul_left h)
  have he0 : 0 ≤ (if p = D.host.d then (p : ℝ) ^ (((P.a * ∑ τ, P.n τ : ℕ) : ℝ) / 4) else 1) := by
    split_ifs <;> positivity
  rw [← rpow_collect hp0, Pair.term, ← map_minorZ, hF]
  refine bd_applyAt0 (lam := lam) D (by positivity) _ _ (minorZ_homogeneous D T) fun f => ?_
  refine bd_coord D (by positivity) (by positivity) (tor0 D ⊤ δ) (fun _ _ => rfl)
    (YYl D (stdL D P.a) (stdL D P.d)) (hL.2.2.2.2 p lam P.a P.d) _ (fun y hy => ?_) f
  rw [iteratedFDeriv_comb _ (fun i => (r i : ℂ))
    (fun i => U D (tor0 D ⊤ δ) (s i) (pullB D (tor0 D ⊤ δ) b (GL3Theta.th0 (lamOf D ⊤ δ) t0))) fun i =>
    contDiff_U_pullB D _ b _ (differentiable_evenTheta D ⊤ δ t0 hC) (s i) _]
  refine Bd.sum (by positivity) _ _ fun i _ => ?_
  have h1 := hr i
  rw [hQn] at h1
  refine (Bd.coe h1).mul ?_
  have := GlobalTheory.T.jets_torsion_translates_cm_theta_product D hI p lam ⊤ δ hC (by simp) t0 ht P.a P.d _ b hb hloc (s i) (M * Q)
    (Nat.mul_pos hM hQ.1) (hs i) hsp _ y hy
  rw [hN] at this
  exact this
end GlobalTheory.NormSum.Term
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7), Inp D → ∀ (S : Finset ℕ) (dl : ℕ → ℝ), Letters D S dl → ∀ (δ t0 : ℂ) (Q : ℕ), Crv D ⊤ δ → GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D ⊤ δ) t0 → GoodLevel D Q → ∀ (P : Pair D ⊤ δ t0 Q) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (g : GA D P.a) (g' k' : GA D P.d), k' ∈ intG D P.d → TrivAt D p (g : GL (Fin P.a) (AE D)) → TrivAt D p ((g' * k' : GA D P.d) : GL (Fin P.d) (AE D)) → ∀ T, P.term g g' T ∈ Qbar ∧ ‖lamC lam (P.term g g' T)‖ ≤ (p : ℝ) ^ (((P.a * ∑ τ, P.n τ : ℕ) : ℝ) * (dl p + (if p = D.host.d then 1 / 4 else 0) + (padicValNat p Q : ℝ)) + ((P.a * P.d : ℕ) : ℝ) * (padicValNat p Q : ℝ)) := by
  first | exact @GlobalTheory.NormSum.Term.term_bound | exact GlobalTheory.NormSum.Term.term_bound | (intros; apply GlobalTheory.NormSum.Term.term_bound <;> assumption)
