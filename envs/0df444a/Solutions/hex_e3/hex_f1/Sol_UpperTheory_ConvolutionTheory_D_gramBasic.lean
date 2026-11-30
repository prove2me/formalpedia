-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.D.gramBasic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:31:23.873363+00:00
-- url     : https://prove2.me/submissions/646f3c3b-8333-47d0-8f26-41d776f4289e

import Definitions.hex_81.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_UniformExportStatement
import Definitions.hex_c3.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalBase
import Definitions.hex_d1.hex_16.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_ConjSep
import Definitions.hex_1e.hex_00.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GramBasic
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
import Theorems.hex_0b.hex_5a.Thm_UpperTheory_ConvolutionTheory_D_conjSep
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


section
open Matrix Polynomial NumberField IsDedekindDomain
open scoped TensorProduct
namespace UpperTheory.ConvolutionTheory.D
private theorem exists_diag {K : Type} [Field K] [IsAlgClosed K] {n : ℕ} (G : Matrix (Fin n) (Fin n) K)
    (hG : G.charpoly.Separable) :
    ∃ (l : Fin n → K) (x : GL (Fin n) K), Function.Injective l ∧ G * x.val = x.val * diagonal l := by
  classical
  have hsp : G.charpoly.Splits := IsAlgClosed.splits _
  have hcard : G.charpoly.roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hG), ← hsp.natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let e := G.charpoly.roots.toFinset.equivFinOfCardEq hcard
  obtain ⟨x, hx⟩ := (conjSep K K n G hG).1 (diagonal fun i => (e.symm i : K)) (by
    rw [Matrix.charpoly_diagonal, e.symm.prod_comp (fun a => (X - C (a : K))),
      Finset.prod_coe_sort _ (fun a : K => X - C a)]
    conv_rhs => rw [hsp.eq_prod_roots_of_monic G.charpoly_monic]
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, (nodup_roots hG).dedup])
  exact ⟨_, x, Subtype.val_injective.comp e.symm.injective, hx⟩
private theorem unit_of_closed {R : Type} [CommRing R] (r : R)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (φ : R →+* K), φ r ≠ 0) : IsUnit r := by
  by_contra hr
  obtain ⟨m, hm, hrm⟩ := exists_max_ideal_of_mem_nonunits hr
  letI := Ideal.Quotient.field m
  refine h (AlgebraicClosure (R ⧸ m)) ((algebraMap (R ⧸ m) _).comp (Ideal.Quotient.mk m)) ?_
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hrm, map_zero]
section
variable {R L : Type} [CommRing R] [CommRing L] [Algebra R L] {n : ℕ} (B : Module.Basis (Fin n) R L)
private theorem units_of_sep (g : L) (hg : (Algebra.leftMulMatrix B g).charpoly.Separable) :
    IsUnit (Matrix.of fun i j => Algebra.trace R L (B i * B j)).det ∧
      IsUnit (Matrix.of fun i j : Fin n => B.repr (g ^ (j : ℕ)) i).det := by
  suffices H : ∀ (K : Type) [Field K] [IsAlgClosed K] (φ : R →+* K),
      φ (Matrix.of fun i j => Algebra.trace R L (B i * B j)).det ≠ 0 ∧
      φ (Matrix.of fun i j : Fin n => B.repr (g ^ (j : ℕ)) i).det ≠ 0 from
    ⟨unit_of_closed _ fun K _ _ φ => (H K φ).1, unit_of_closed _ fun K _ _ φ => (H K φ).2⟩
  intro K _ _ φ
  let ρ : L →+* Matrix (Fin n) (Fin n) K := φ.mapMatrix.comp (Algebra.leftMulMatrix B).toRingHom
  have hρ : ∀ z, ρ z = (Algebra.leftMulMatrix B z).map φ := fun _ => rfl
  obtain ⟨l, x, hl, hx⟩ := exists_diag (ρ g) (by rw [hρ, Matrix.charpoly_map]; exact hg.map)
  let τ : L → Matrix (Fin n) (Fin n) K := fun z => (x⁻¹).val * ρ z * x.val
  have hτmul : ∀ z w, τ (z * w) = τ z * τ w := fun z w => by
    simp only [τ, map_mul, mul_assoc, Units.mul_inv_cancel_left]
  have hτg : τ g = diagonal l := by
    simp only [τ, mul_assoc, hx, Units.inv_mul_cancel_left]
  have hd : ∀ z, τ z = diagonal fun i => τ z i i := fun z => by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · have h := congrFun (congrFun (show τ z * diagonal l = diagonal l * τ z by
        rw [← hτg, ← hτmul, ← hτmul, mul_comm]) i) j
      rw [mul_diagonal, diagonal_mul, mul_comm (l i)] at h
      rw [diagonal_apply_ne _ hij]
      by_contra h0
      exact hij (hl (mul_left_cancel₀ h0 h)).symm
  have hpow : ∀ j : ℕ, τ (g ^ j) = diagonal fun i => l i ^ j := fun j => by
    induction j with
    | zero => simp [τ]
    | succ j ih => rw [pow_succ, hτmul, ih, hτg, diagonal_mul_diagonal]; simp [pow_succ]
  let w : Fin n → K := (x⁻¹).val *ᵥ fun i => φ (B.repr 1 i)
  have hw : ∀ z i, ((x⁻¹).val *ᵥ fun i => φ (B.repr z i)) i = w i * τ z i i := fun z i => by
    have h1 : (fun i => φ (B.repr z i)) = ρ z *ᵥ fun i => φ (B.repr 1 i) := by
      funext i
      have := congrFun (Algebra.leftMulMatrix_mulVec_repr B z 1) i
      rw [mul_one] at this
      rw [← this, hρ, RingHom.map_mulVec]; rfl
    have h2 : (x⁻¹).val * ρ z = τ z * (x⁻¹).val := by
      simp only [τ, Units.mul_inv_cancel_right]
    rw [h1, mulVec_mulVec, h2, ← mulVec_mulVec, hd z, mulVec_diagonal, mul_comm]
    simp [w]
  have hxd : (x⁻¹).val.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 (x⁻¹).isUnit).ne_zero
  have hE : (x⁻¹).val = diagonal w * Matrix.of fun i j => τ (B j) i i := by
    ext i j
    rw [diagonal_mul, of_apply, ← hw]
    simp [mulVec, dotProduct, Finsupp.single_apply, apply_ite φ]
  rw [hE, det_mul] at hxd
  constructor
  · have : (Matrix.of fun i j => Algebra.trace R L (B i * B j)).map φ =
        (Matrix.of fun i j => τ (B j) i i)ᵀ * Matrix.of fun i j => τ (B j) i i := by
      ext i j
      have h1 : (τ (B i * B j)).trace = (ρ (B i * B j)).trace := by
        simp only [τ]
        rw [trace_mul_comm, Units.mul_inv_cancel_left]
      rw [map_apply, of_apply, Algebra.trace_eq_matrix_trace B, AddMonoidHom.map_trace, ← hρ, ← h1,
        hτmul, hd (B i), hd (B j), diagonal_mul_diagonal, trace_diagonal]
      simp [Matrix.mul_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, this, det_mul, det_transpose]
    exact mul_ne_zero (right_ne_zero_of_mul hxd) (right_ne_zero_of_mul hxd)
  · have : (x⁻¹).val * (Matrix.of fun i j : Fin n => B.repr (g ^ (j : ℕ)) i).map φ =
        diagonal w * vandermonde l := by
      ext i j
      rw [diagonal_mul, vandermonde_apply]
      have := hw (g ^ (j : ℕ)) i
      rw [hpow, diagonal_apply_eq] at this
      rw [← this]; rfl
    have h2 := congrArg det this
    rw [det_mul, det_mul] at h2
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    exact right_ne_zero_of_mul (h2 ▸ mul_ne_zero (left_ne_zero_of_mul hxd)
      (det_vandermonde_ne_zero_iff.2 hl))
private theorem comm_of_sep (g : L) (hg : (Algebra.leftMulMatrix B g).charpoly.Separable)
    (y : Matrix (Fin n) (Fin n) R) (hy : y * Algebra.leftMulMatrix B g = Algebra.leftMulMatrix B g * y) :
    ∃ z, y = Algebra.leftMulMatrix B z := by
  refine ⟨B.equivFun.symm (y *ᵥ B.repr 1), ?_⟩
  refine ((isUnit_iff_isUnit_det _).2 (units_of_sep B g hg).2).mul_right_cancel ?_
  ext i j
  have h1 : ∀ M : Matrix (Fin n) (Fin n) R,
      (M * Matrix.of fun i j : Fin n => B.repr (g ^ (j : ℕ)) i) i j = (M *ᵥ B.repr (g ^ (j : ℕ))) i :=
    fun M => rfl
  have h2 : y * Algebra.leftMulMatrix B (g ^ (j : ℕ)) = Algebra.leftMulMatrix B (g ^ (j : ℕ)) * y := by
    rw [map_pow]; exact (Commute.pow_right hy _).eq
  rw [h1, h1, Algebra.leftMulMatrix_mulVec_repr, mul_comm, ← Algebra.leftMulMatrix_mulVec_repr,
    ← mul_one (g ^ (j : ℕ)), ← Algebra.leftMulMatrix_mulVec_repr, mul_one, mulVec_mulVec, h2,
    ← mulVec_mulVec]
  congr 1
  exact (B.equivFun.apply_symm_apply _).symm
end
section
variable {k R A : Type} [CommRing k] [CommRing R] [Algebra k R] [CommRing A] [Algebra k A] {n : ℕ}
  (b : Module.Basis (Fin n) k A)
private theorem gramL_apply (s : R ⊗[k] A) (i j : Fin n) : gramL b s i j =
    Algebra.trace R _ (s * (Algebra.TensorProduct.basis R b i * Algebra.TensorProduct.basis R b j)) := by
  simp [gramL, Algebra.TensorProduct.basis_apply]
private theorem gramL_mul (s z : R ⊗[k] A) : gramL b s * mat b z = gramL b (s * z) := by
  ext i j
  rw [Matrix.mul_apply, gramL_apply, mul_assoc, mul_left_comm z,
    ← (Algebra.TensorProduct.basis R b).sum_repr (z * _)]
  simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul, gramL_apply, mat,
    Algebra.leftMulMatrix_eq_repr_mul, smul_eq_mul, mul_comm]
private theorem gramL_tr (s : R ⊗[k] A) : (gramL b s)ᵀ = gramL b s := by
  ext i j
  rw [transpose_apply, gramL_apply, gramL_apply, mul_comm (Algebra.TensorProduct.basis R b i)]
private theorem mat_io (c : R ≃ₐ[k] R) (z : R ⊗[k] A) : mat b (io c A z) = (mat b z).map c := by
  have h1 : ∀ y i, (Algebra.TensorProduct.basis R b).repr (io c A y) i =
      c ((Algebra.TensorProduct.basis R b).repr y i) := fun y i => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul r a => simp [io, Algebra.TensorProduct.basis_repr_tmul]
    | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv]
  ext i j
  rw [map_apply, mat, mat, Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, ← h1,
    map_mul (io c A)]
  simp [io, Algebra.TensorProduct.basis_apply]
private theorem mat_one_tmul (x : A) :
    mat b ((1 : R) ⊗ₜ[k] x) = (Algebra.leftMulMatrix b x).map (algebraMap k R) := by
  ext i j
  simp [mat, Algebra.leftMulMatrix_eq_repr_mul, Algebra.TensorProduct.basis_apply,
    Algebra.TensorProduct.basis_repr_tmul]
private theorem gramL_eq (s : R ⊗[k] A) : gramL b s = gram R b 1 * mat b s := by
  rw [gram, gramL_mul, ← Algebra.TensorProduct.one_def, one_mul]
end
end UpperTheory.ConvolutionTheory.D
end

set_option autoImplicit false
open Matrix Polynomial NumberField IsDedekindDomain
open scoped TensorProduct
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.D
namespace UpperTheory.ConvolutionTheory.D
theorem _root_.solution : GramBasic := by
  intro k R _ _ _ A _ _ n b c _
  have hdet : ∀ s, (gramL b s).det = Algebra.norm R s * (gram R b 1).det := fun s => by
    rw [gramL_eq, det_mul, mul_comm, Algebra.norm_eq_matrix_det (Algebra.TensorProduct.basis R b)]
    rfl
  refine ⟨fun s z => ⟨?_, gramL_mul b s z, ?_, hdet s⟩, fun x => ⟨?_, ?_⟩, fun g hg => ?_⟩
  · rw [ct, ← mat_io, ← gramL_tr b s, ← transpose_mul, gramL_mul, gramL_tr, mul_comm]
  · rw [ct, ← gramL_tr b (io c A s)]
    congr 1
    ext i j
    simp only [map_apply, gramL, of_apply,
      Algebra.trace_eq_matrix_trace (Algebra.TensorProduct.basis R b)]
    rw [AddMonoidHom.map_trace]
    refine (congrArg trace (mat_io b c _).symm).trans ?_
    rw [map_mul]
    simp [io, mat]
  · ext i j
    simp only [gram, map_apply, gramL, of_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      Algebra.trace_eq_matrix_trace (Algebra.TensorProduct.basis R b), Algebra.trace_eq_matrix_trace b]
    rw [AddMonoidHom.map_trace]
    exact congrArg trace (mat_one_tmul b _)
  · rw [gram, gramL_eq, det_mul, mul_comm, mat_one_tmul, Algebra.norm_eq_matrix_det b, RingHom.map_det]
    rfl
  · have hu : IsUnit (gram R b (1 : A)).det := by
      convert (units_of_sep (Algebra.TensorProduct.basis R b) g.val hg.2).1 using 2
      ext i j
      rw [gram, gramL_apply, ← Algebra.TensorProduct.one_def, one_mul, of_apply]
    refine ⟨hu, fun s t hst => ?_, comm_of_sep _ g.val hg.2⟩
    rw [gramL_eq b s, gramL_eq b t] at hst
    exact Algebra.leftMulMatrix_injective _ (((isUnit_iff_isUnit_det _).2 hu).mul_left_cancel hst)
end UpperTheory.ConvolutionTheory.D
