-- Prove2me | solution 1 for UpperTheory.V.Hi.sqBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:55:42.769152+00:00
-- url     : https://prove2.me/submissions/5cac736e-00b8-4374-82b9-4a6b21951657

import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_62.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BideterminantRowWeightDominance
import Definitions.hex_6d.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BideterminantAntidiagEvalWeightUnitSupport
import Definitions.hex_be.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_SqBasis
import Theorems.hex_4b.hex_9b.Thm_Formalism_BasicNotions_factNatW
import Theorems.hex_75.hex_aa.Thm_Formalism_FrobeniusOrbits_ThickExists_coeff_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f5.hex_c3.Thm_Formalism_GradedWeylDivisibility_bidetMem
import Theorems.hex_70.hex_f4.Thm_Formalism_GradedWeylDivisibility_column_lex_bideterminant
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_70.hex_e8.Thm_Formalism_GradedWeylDivisibility_dualWeylSat
import Theorems.hex_94.hex_08.Thm_Formalism_GradedWeylDivisibility_hwMem
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
import Theorems.hex_55.hex_6b.Thm_Formalism_GradedWeylDivisibility_ldlat_linInd_base
import Theorems.hex_cc.hex_b4.Thm_Formalism_GradedWeylDivisibility_ldlat_map_bidet
import Theorems.hex_00.hex_8f.Thm_Formalism_GradedWeylDivisibility_ldtwist_map_rowAct
import Theorems.hex_e6.hex_48.Thm_Formalism_GradedWeylDivisibility_rowActDiagWeight
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis
import Theorems.hex_d2.hex_c4.Thm_Formalism_GradedWeylDivisibility_sSIdxFinite
import Theorems.hex_64.hex_b3.Thm_Formalism_GradedWeylDivisibility_span_map_weightBasis_eq_dualWeyl
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
import Theorems.hex_6d.hex_41.Thm_UpperTheory_bideterminant_antidiag_eval_weight_unit_support
import Theorems.hex_ec.hex_05.Thm_UpperTheory_bideterminant_row_weight_dominance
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


section
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Branching Matrix
namespace UpperTheory.V.Hi
private theorem map_sqAct {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ} (lam : DomWeight n)
    (g : GL (Fin n) R) (f : MvPolynomial (Fin n × Fin n) R) :
    MvPolynomial.map φ (sqAct R n lam g f) = sqAct S n lam (GeneralLinearGroup.map φ g) (MvPolynomial.map φ f) := by
  have h : φ (detPow R n g lam.detShift) = detPow S n (GeneralLinearGroup.map φ g) lam.detShift := by
    unfold detPow
    rw [GeneralLinearGroup.map_det, ← map_zpow (Units.map (φ : R →* S))]
    rfl
  unfold sqAct
  rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul, h, ldtwist_map_rowAct, Matrix.transpose_map]
  rfl
private theorem cong {O : Type} [CommRing O] [IsDomain O] {n : ℕ} (lam : DomWeight n) {c : O} (hc : c ≠ 0)
    (g : GL (Fin n) O) (hg : ∀ i j, c ∣ (g.val - 1) i j) (f : nablaSq O n lam) :
    ∃ h ∈ nablaSq O n lam, sqAct O n lam g f = f + c • h := by
  let π := Ideal.Quotient.mk (Ideal.span {c})
  have h1 : GeneralLinearGroup.map π g = 1 := by
    ext i j
    have := (Ideal.Quotient.eq_zero_iff_dvd c _).2 (hg i j)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
    refine this.trans ?_
    simp only [Matrix.one_apply, Units.val_one]
    split_ifs <;> simp
  have h2 : MvPolynomial.map π (sqAct O n lam g f - f.1) = 0 := by
    rw [map_sub, map_sqAct, h1, sub_eq_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun (sqRep _ n lam).map_one
      ⟨_, dualWeylMap _ _ π n n _ _ f.2⟩)
  obtain ⟨h, hh⟩ : C c ∣ sqAct O n lam g f - f.1 := by
    rw [C_dvd_iff_dvd_coeff]
    intro m
    rw [← Ideal.Quotient.eq_zero_iff_dvd, ← coeff_map, h2, coeff_zero]
  rw [← smul_eq_C_mul] at hh
  refine ⟨h, dualWeylSat O n n _ c h hc ?_, by rw [← hh]; abel⟩
  rw [← hh]
  exact sub_mem (sqRep O n lam g f).2 f.2
private theorem prod_wt {K : Type} [Field K] {n : ℕ} (t : Fin n → K) (ht : ∀ i, t i ≠ 0) (s : ℤ) (μ : Fin n → ℕ) :
    (∏ i, t i) ^ s * ∏ i, t i ^ μ i = ∏ i, t i ^ ((μ i : ℤ) + s) := by
  rw [← Finset.prod_zpow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [zpow_add₀ (ht i), zpow_natCast, mul_comm]
private theorem detPow_eq {K : Type} [Field K] {n : ℕ} (g : GL (Fin n) K) (hg : ∀ i j, j < i → g.val i j = 0) (s : ℤ) :
    detPow K n g s = (∏ i, g.val i i) ^ s ∧ ∀ i, g.val i i ≠ 0 := by
  have h : g.val.det = ∏ i, g.val i i := det_of_upperTriangular fun i j h => hg i j h
  refine ⟨?_, fun i => Finset.prod_ne_zero_iff.1 (h.symm.trans_ne g.det_ne_zero) i (Finset.mem_univ _)⟩
  unfold detPow
  rw [Units.val_zpow_eq_zpow_val, ← h]
  rfl
end UpperTheory.V.Hi
end

set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Branching Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Hi
namespace UpperTheory.V.Hi
theorem _root_.solution (O K : Type) [CommRing O] [IsDomain O] [Field K] [Algebra O K] (hinj : Function.Injective (algebraMap O K))
    (n : ℕ) (lam : DomWeight n) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (k0 : κ) (b : Module.Basis κ K (nablaSq K n lam)) (μ : κ → Fin n → ℤ),
      (∀ (c : O), c ≠ 0 → ∀ g : GL (Fin n) O, (∀ i j, c ∣ (g.val - 1) i j) → ∀ i j, ∃ x,
        b.repr (sqRep K n lam (GeneralLinearGroup.map (algebraMap O K) g) (b j)) i =
          (if i = j then 1 else 0) + algebraMap O K (c * x)) ∧
      (∀ g : GL (Fin n) K, (∀ i j, j < i → g.val i j = 0) → ∀ j,
        b.repr (sqRep K n lam g (b j)) k0 = if j = k0 then ∏ i, g.val i i ^ μ k0 i else 0) ∧
      (∀ (g : GL (Fin n) K) (t : Fin n → K), g.val = diagonal t → ∀ j, sqRep K n lam g (b j) = (∏ i, t i ^ μ j i) • b j) ∧
      (∀ i, μ k0 i = lam.w i.rev) ∧
      (∀ j (a : Fin n → ℤ), Antitone a → ∑ i, a i * μ k0 i ≤ ∑ i, a i * μ j i) ∧
      ∀ j, j ≠ k0 → ∑ i : Fin n, ((n : ℤ) - 1 - (i : ℕ)) * μ k0 i < ∑ i : Fin n, ((n : ℤ) - 1 - (i : ℕ)) * μ j i := by
  classical
  obtain ⟨bO, hb, hb'⟩ := sSBasis O n n lam.natW
  haveI : Finite (ssIdx n n lam.natW) := (sSIdxFinite n n _).to_subtype
  letI := Fintype.ofFinite (ssIdx n n lam.natW)
  have hli := ldlat_linInd_base hinj hb.1
  have hsp := span_map_weightBasis_eq_dualWeyl (K := K) hb
  let b : Module.Basis (ssIdx n n lam.natW) K (nablaSq K n lam) :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hsp)
  have hbc : ∀ j, (b j : MvPolynomial (Fin n × Fin n) K) = MvPolynomial.map (algebraMap O K) (bO j) := fun j => by
    simp only [b, Module.Basis.map_apply]
    exact congrArg Subtype.val (Module.Basis.span_apply hli j)
  choose N sz hsz I hsh hI hbI using fun m => (hb' m).2.2
  have hexp : ∀ m, bidetExp (sz m) (hsz m) (I m) = m.1 := fun m => by
    rw [← (column_lex_bideterminant O n n _ _ (hsz m) _ (hI m)).1, ← hbI, (hb' m).1]
  have hbK : ∀ j, (b j : MvPolynomial (Fin n × Fin n) K) = bideterminant K (sz j) (hsz j) (I j) := fun j => by
    rw [hbc, hbI, ldlat_map_bidet]
  let J : Fin n × Fin n → K := fun v => if v.1 = Fin.rev v.2 then 1 else 0
  let ℓ : nablaSq K n lam →ₗ[K] K := (aeval J).toLinearMap ∘ₗ (nablaSq K n lam).subtype
  have hℓ : ∀ f, ℓ f = eval J f := fun f => by simp [ℓ, coe_aeval_eq_eval]
  have hne : Nonempty (ssIdx n n lam.natW) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := hwMem O n n le_rfl _ (factNatW n lam).1
    rw [← hb.2.1, Set.range_eq_empty, Submodule.span_empty] at h1
    exact hwNe O n n le_rfl _ h1
  obtain ⟨k0, hk0⟩ : ∃ k0, ℓ (b k0) ≠ 0 := by
    by_contra h
    push_neg at h
    obtain ⟨m⟩ := hne
    let I' : ∀ k, Fin (sz m k) → Fin n := fun k p => ⟨n - sz m k + p, by have := hsz m k; have := p.2; omega⟩
    have h0 : ℓ = 0 := b.ext h
    have h1 := (UpperTheory.bideterminant_antidiag_eval_weight_unit_support K n _ (sz m) (hsz m) I').2.1 fun k p => by have := hsz m k; simp only [I']; omega
    have h2 := hℓ ⟨bideterminant K (sz m) (hsz m) I', by
      have := bidetMem K n n _ (sz m) (hsz m) I'
      rwa [hsh] at this⟩
    rw [h0] at h2
    exact h1.ne_zero h2.symm
  have hbot : ∀ m, ℓ (b m) ≠ 0 → ∀ k p, (I m k p : ℕ) + sz m k = n + p := fun m hm =>
    (UpperTheory.bideterminant_antidiag_eval_weight_unit_support K n _ (sz m) (hsz m) (I m)).2.2 (hI m) (by rwa [hℓ, hbK] at hm)
  have hW := fun m => UpperTheory.bideterminant_row_weight_dominance n _ (sz m) (hsz m) (I m) (hI m)
  have huniq : ∀ m, (∀ k p, (I m k p : ℕ) + sz m k = n + p) → m = k0 := fun m hm => Subtype.ext (by
    rw [← hexp, ← hexp]
    exact ((hW k0).2.2 (hbot k0 hk0)).2 _ _ _ _ hm (by rw [hsh, hsh]))
  have hw0 : ∀ i, rowWt k0.1 i = lam.natW i.rev := fun i => by
    rw [← hexp, ((hW k0).2.2 (hbot k0 hk0)).1, hsh]
  have hco : ∀ f, b.repr f k0 = ℓ f / ℓ (b k0) := fun f => by
    have : b.coord k0 = (ℓ (b k0))⁻¹ • ℓ := b.ext fun j => by
      by_cases hj : j = k0
      · subst hj; simp [hk0]
      · have : ℓ (b j) = 0 := by
          by_contra h; exact hj (huniq j (hbot j h))
        simp [this, hj]
    rw [← Module.Basis.coord_apply, this, LinearMap.smul_apply, smul_eq_mul, div_eq_inv_mul]
  refine ⟨_, inferInstance, inferInstance, k0, b, fun m i => (rowWt m.1 i : ℤ) + lam.detShift, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc g hg i j
    obtain ⟨h, hh, e⟩ := cong lam hc g hg ⟨bO j, by
      change _ ∈ dualWeyl _ _ _ _
      rw [← hb.2.1]; exact Submodule.subset_span ⟨j, rfl⟩⟩
    change _ ∈ dualWeyl _ _ _ _ at hh
    rw [← hb.2.1, Submodule.mem_span_range_iff_exists_fun] at hh
    obtain ⟨x, rfl⟩ := hh
    refine ⟨x i, ?_⟩
    have : sqRep K n lam (GeneralLinearGroup.map (algebraMap O K) g) (b j) =
        b j + ∑ i, algebraMap O K (c * x i) • b i := by
      apply Subtype.ext
      rw [sqRep_coe, hbc, ← map_sqAct, e]
      simp [hbc, smul_eq_C_mul, Finset.mul_sum, mul_assoc]
    rw [this, map_add, b.repr_self, Finsupp.add_apply, congrFun (b.repr_sum_self _) i, Finsupp.single_apply]
    simp only [eq_comm]
  · intro g hg j
    have : ℓ (sqRep K n lam g (b j)) = (∏ i, g.val i i ^ ((rowWt k0.1 i : ℤ) + lam.detShift)) * ℓ (b j) := by
      rw [hℓ, hℓ, sqRep_coe, sqAct, smul_eval, hbK, (UpperTheory.bideterminant_antidiag_eval_weight_unit_support K n _ _ (hsz j) (I j)).1 _ hg, (detPow_eq g hg _).1,
        ← mul_assoc, hsh, ← prod_wt _ (detPow_eq g hg 0).2]
      simp only [hw0]
      rfl
    rw [hco, this, mul_div_assoc, ← hco]
    simp [Finsupp.single_apply]
  · intro g t hg j
    have hu : ∀ i j, j < i → g.val i j = 0 := fun i j h => by rw [hg, diagonal_apply_ne _ h.ne']
    have hd := detPow_eq g hu lam.detShift
    simp only [hg, diagonal_apply_eq] at hd
    apply Subtype.ext
    have hwt : IsWeightedHomogeneous (rowW n n) (b j : MvPolynomial (Fin n × Fin n) K) (rowWt j.1) := by
      rw [hbc]
      intro d hd
      refine hb.2.2 j fun h0 => hd ?_
      rw [coeff_map, h0, map_zero]
    rw [sqRep_coe, sqAct, hg, diagonal_transpose, rowActDiagWeight K n n t _ _ hwt, smul_smul, hd.1, prod_wt _ hd.2]
    rfl
  · intro i
    simp only [hw0]
    exact (factNatW n lam).2.1 _
  · intro j a ha
    have := (hW j).1 a ha
    rw [hexp, hsh] at this
    simp only [mul_add, Finset.sum_add_distrib, hw0]
    linarith
  · intro j hj
    by_contra h
    refine hj (huniq j ((hW j).2.1 ?_))
    rw [hexp, hsh]
    simp only [mul_add, Finset.sum_add_distrib, hw0] at h
    linarith
end UpperTheory.V.Hi
