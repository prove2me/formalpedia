-- Prove2me | solution 1 for GaussFlowTest.lemma_D_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:00:43.168161+00:00
-- url     : https://prove2.me/submissions/1ef4346d-a3a2-464d-aaaf-7b81db8e996d

import Definitions.hex_e3.hex_c6.Def_GaussFlowTest_Basic

open GaussFlowTest
open GaussTesting Asymptotics

/-- `‖ψ‖² = Σ |ψ i|²` in `ℓ²`. -/
private lemma hasSum_sq_norm {ι : Type*} (f : Ell2 ι) : HasSum (fun i => ‖f i‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) f
  have h2 : ((2 : ENNReal)).toReal = (2 : ℕ) := by norm_num
  rw [h2] at h
  simp only [Real.rpow_natCast] at h
  exact h

private lemma hasSum_prod_sq {ι : Type*} : ∀ (k : ℕ) (ψs : Fin k → Ell2 ι),
    HasSum (fun x : Fin k → ι => ∏ j, ‖ψs j (x j)‖ ^ 2) (∏ j, ‖ψs j‖ ^ 2)
  | 0, ψs => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact hasSum_unique (fun _ : Fin 0 → ι => (1 : ℝ))
  | k + 1, ψs => by
    have h1 := hasSum_sq_norm (ψs 0)
    have h2 := hasSum_prod_sq k (fun j => ψs j.succ)
    have hs := Summable.mul_of_nonneg h1.summable h2.summable (fun _ => sq_nonneg _)
      (fun _ => Finset.prod_nonneg (fun _ _ => sq_nonneg _))
    have h3 := HasSum.mul h1 h2 hs
    have hfun : (fun x : Fin (k + 1) → ι => ∏ j, ‖ψs j (x j)‖ ^ 2) ∘
        (Fin.consEquiv (fun _ : Fin (k + 1) => ι)) =
        fun p : ι × (Fin k → ι) => ‖ψs 0 p.1‖ ^ 2 * ∏ j, ‖ψs j.succ (p.2 j)‖ ^ 2 := by
      funext p
      simp only [Function.comp, Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero,
        Fin.cons_succ]
    have hval : ∏ j : Fin (k + 1), ‖ψs j‖ ^ 2 = ‖ψs 0‖ ^ 2 * ∏ j : Fin k, ‖ψs j.succ‖ ^ 2 :=
      Fin.prod_univ_succ _
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => ι)).hasSum_iff, hfun, hval]
    exact h3

private lemma norm_prodVec {ι : Type*} {k : ℕ} (ψs : Fin k → Ell2 ι) :
    ‖prodVec ψs‖ = ∏ j, ‖ψs j‖ := by
  have h1 := hasSum_sq_norm (prodVec ψs)
  have h2 := hasSum_prod_sq k ψs
  have hco : (fun x => ‖(prodVec ψs) x‖ ^ 2) = fun x : Fin k → ι => ∏ j, ‖ψs j (x j)‖ ^ 2 := by
    funext x
    show ‖∏ j, ψs j (x j)‖ ^ 2 = _
    rw [norm_prod, Finset.prod_pow]
  rw [hco] at h1
  have h3 := h1.unique h2
  rw [Finset.prod_pow] at h3
  exact (pow_left_inj₀ (norm_nonneg _) (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    two_ne_zero).1 h3

private lemma prod_update_eq {ι : Type*} {k : ℕ} [DecidableEq (Fin k)] (m : Fin k → Ell2 ι) (i : Fin k) (u : Ell2 ι)
    (x : Fin k → ι) :
    ∏ j, (Function.update m i u j) (x j) = u (x i) * ∏ j ∈ Finset.univ.erase i, m j (x j) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rw [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl (fun j hj => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The product vector as a multilinear map. -/
private noncomputable def prodML (ι : Type*) (k : ℕ) :
    MultilinearMap ℂ (fun _ : Fin k => Ell2 ι) (Ell2 (Fin k → ι)) where
  toFun ψs := prodVec ψs
  map_update_add' m i v w := by
    apply lp.ext
    funext x
    show ∏ j, (Function.update m i (v + w) j) (x j) =
      ∏ j, (Function.update m i v j) (x j) + ∏ j, (Function.update m i w j) (x j)
    rw [prod_update_eq, prod_update_eq, prod_update_eq]
    simp only [lp.coeFn_add, Pi.add_apply]
    ring
  map_update_smul' m i c v := by
    apply lp.ext
    funext x
    show ∏ j, (Function.update m i (c • v) j) (x j) = c * ∏ j, (Function.update m i v j) (x j)
    rw [prod_update_eq, prod_update_eq]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- The product vector as a continuous multilinear map. -/
private noncomputable def prodCML (ι : Type*) (k : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k => Ell2 ι) (Ell2 (Fin k → ι)) :=
  (prodML ι k).mkContinuous 1 (fun m => by
    rw [one_mul]
    exact (norm_prodVec m).le)

private lemma prodCML_apply {ι : Type*} {k : ℕ} (m : Fin k → Ell2 ι) :
    prodCML ι k m = prodVec m := rfl

section Perm

variable {ι : Type*} {q : ℕ}

private lemma permVec_sub (σ : Equiv.Perm (Fin q)) (f g : Ell2 (Fin q → ι)) :
    permVec σ (f - g) = permVec σ f - permVec σ g := by
  apply lp.ext
  funext x
  simp [permVec_apply]

private lemma permVec_permVec_symm (σ : Equiv.Perm (Fin q)) (f : Ell2 (Fin q → ι)) :
    permVec σ (permVec σ.symm f) = f := by
  apply lp.ext
  funext x
  simp [permVec_apply]

private lemma inner_permVec (σ : Equiv.Perm (Fin q)) (f g : Ell2 (Fin q → ι)) :
    inner ℂ (permVec σ f) (permVec σ g) = inner ℂ f g := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact (Equiv.arrowCongr σ (Equiv.refl ι)).tsum_eq (fun y => inner ℂ (f y) (g y))

private lemma permVec_tpow (σ : Equiv.Perm (Fin q)) (ψ : Ell2 ι) :
    permVec σ (tpow q ψ) = tpow q ψ := by
  apply lp.ext
  funext x
  show ∏ j, ψ (x (σ.symm j)) = ∏ j, ψ (x j)
  exact Equiv.prod_comp σ.symm (fun j => ψ (x j))

private lemma permVec_prodVec_update (σ : Equiv.Perm (Fin q)) (ψ v : Ell2 ι) (a : Fin q) :
    permVec σ (prodVec (Function.update (fun _ : Fin q => ψ) a v)) =
      prodVec (Function.update (fun _ : Fin q => ψ) (σ.symm a) v) := by
  apply lp.ext
  funext x
  show ∏ j, (Function.update (fun _ : Fin q => ψ) a v j) (x (σ.symm j)) =
    ∏ j, (Function.update (fun _ : Fin q => ψ) (σ.symm a) v j) (x j)
  rw [← Equiv.prod_comp σ (fun j => (Function.update (fun _ : Fin q => ψ) a v j) (x (σ.symm j)))]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  simp only [Equiv.symm_apply_apply]
  by_cases hk : k = σ.symm a
  · subst hk
    simp
  · have : σ k ≠ a := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
    rw [Function.update_of_ne this, Function.update_of_ne hk]

private lemma proj_permVec (K : ClosedSubmodule ℂ (Ell2 (Fin q → ι))) (hK : PermInvariant K)
    (σ : Equiv.Perm (Fin q)) (f : Ell2 (Fin q → ι)) :
    proj K (permVec σ f) = permVec σ (proj K f) := by
  unfold proj
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hK σ _ (Submodule.starProjection_apply_mem _ _)
  · intro w hw
    rw [← permVec_sub, ← permVec_permVec_symm σ w, inner_permVec]
    exact Submodule.starProjection_inner_eq_zero f _ (hK σ.symm w hw)

end Perm

theorem solution {ι : Type*} (q : ℕ) (hq : 1 ≤ q) (K : ClosedSubmodule ℂ (Ell2 (Fin q → ι)))
    (hK : PermInvariant K) (ψ : Ell2 ι) (hψ : ‖ψ‖ = 1) :
    (∃ χ : Ell2 ι, IsChi K ψ χ) ∧
      ∀ χ : Ell2 ι, IsChi K ψ χ →
        inner ℂ ψ χ = 0 ∧ IsSphereGrad (rejProb K) ψ ((-(2 * (q : ℂ))) • χ) := by
  classical
  set last : Fin q := ⟨q - 1, by omega⟩ with hlast
  have hlast_iff : ∀ a : Fin q, a.val + 1 = q → a = last := fun a ha => Fin.ext (by simp [hlast]; omega)
  have hlast_val : last.val + 1 = q := by simp [hlast]; omega
  set M := prodCML ι q with hM
  set L : Ell2 ι →L[ℂ] Ell2 (Fin q → ι) := M.toContinuousLinearMap (fun _ => ψ) last with hL
  have hLapp : ∀ v, L v = prodVec (Function.update (fun _ : Fin q => ψ) last v) := fun v => rfl
  set Ψ := tpow q ψ with hΨ
  set PΨ := proj K Ψ with hPΨ
  set p := accProb K ψ with hp
  have hΨprod : prodVec (fun _ : Fin q => ψ) = Ψ := rfl
  -- ⟪Ψ, PΨ⟫ = p
  have hidemP : ∀ x, proj K (proj K x) = proj K x := fun x =>
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
  have hsymP : ∀ x y, inner ℂ (proj K x) y = inner ℂ x (proj K y) := fun x y =>
    Submodule.inner_starProjection_left_eq_right _ x y
  have hPP : inner ℂ Ψ PΨ = (p : ℂ) := by
    have h1 : inner ℂ Ψ PΨ = inner ℂ PΨ PΨ := by
      calc inner ℂ Ψ PΨ = inner ℂ Ψ (proj K (proj K Ψ)) := by rw [hidemP]
        _ = inner ℂ (proj K Ψ) (proj K Ψ) := (hsymP Ψ (proj K Ψ)).symm
    rw [h1, inner_self_eq_norm_sq_to_K, hp]
    simp only [accProb]
    push_cast
    rfl
  constructor
  · let φ : Ell2 ι →L[ℂ] ℂ := (innerSL ℂ PΨ).comp L - (p : ℂ) • innerSL ℂ ψ
    refine ⟨(InnerProductSpace.toDual ℂ (Ell2 ι)).symm φ, ?_⟩
    intro a ha v
    rw [hlast_iff a ha, ← inner_conj_symm, InnerProductSpace.toDual_symm_apply]
    simp only [φ, ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
      innerSL_apply_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, map_sub, map_mul,
      Complex.conj_ofReal, inner_conj_symm, hLapp]
    rfl
  · intro χ hχ
    have hχ' : ∀ v, inner ℂ v χ = inner ℂ (L v) PΨ - (p : ℂ) * inner ℂ v ψ := fun v => by
      rw [hLapp]; exact hχ last hlast_val v
    have horth : inner ℂ ψ χ = 0 := by
      rw [hχ' ψ, hLapp]
      have hup : Function.update (fun _ : Fin q => ψ) last ψ = fun _ => ψ := by
        funext j; by_cases hj : j = last <;> simp [hj]
      rw [hup, hΨprod, hPP, inner_self_eq_norm_sq_to_K, hψ]
      simp
    refine ⟨horth, ?_, ?_⟩
    · rw [inner_smul_right, horth, mul_zero, Complex.zero_re]
    · intro γ v hγ1 hγ0 hγd
      -- derivative of the tensor power along the curve
      have hpi : HasDerivAt
          (fun t : ℝ => ((fun _ : Fin q => γ t) : (i : Fin q) → (fun _ : Fin q => Ell2 ι) i))
          ((fun _ => v) : (i : Fin q) → (fun _ : Fin q => Ell2 ι) i) 0 :=
        hasDerivAt_pi.2 (fun _ => hγd)
      have hF := ((M.hasFDerivAt (fun _ => γ 0)).restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hpi
      rw [hγ0] at hF
      set D := ∑ a : Fin q, prodVec (Function.update (fun _ : Fin q => ψ) a v) with hDdef
      have hval : (ContinuousLinearMap.restrictScalars ℝ (M.linearDeriv fun _ => ψ))
          (fun _ => v) = D := by
        rw [ContinuousLinearMap.coe_restrictScalars', ContinuousMultilinearMap.linearDeriv_apply]
        rfl
      rw [hval] at hF
      have hF' : HasDerivAt (fun t => tpow q (γ t)) D 0 := hF
      have hPF : HasDerivAt (fun t => proj K (tpow q (γ t))) (proj K D) 0 :=
        ((proj K).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hF'
      have hG := hF'.inner ℂ hPF
      have hR : HasDerivAt (fun t => rejProb K (γ t))
          (-(Complex.reCLM (inner ℂ (tpow q (γ 0)) (proj K D) + inner ℂ D (proj K (tpow q (γ 0))))))
          0 := by
        have := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hG).const_sub 1
        exact this
      rw [hγ0] at hR
      convert hR using 1
      -- tangency: Re ⟪v, ψ⟫ = 0
      have htan : (inner ℂ v ψ).re = 0 := by
        have h1 := hγd.inner ℂ hγd
        have h2 : HasDerivAt (fun t => inner ℂ (γ t) (γ t)) 0 0 := by
          have : (fun t => inner ℂ (γ t) (γ t)) = fun _ => (1 : ℂ) := by
            funext t
            rw [inner_self_eq_norm_sq_to_K, hγ1 t]
            simp
          rw [this]
          exact hasDerivAt_const _ _
        have h3 := h1.unique h2
        rw [hγ0] at h3
        have h4 := congrArg Complex.re h3
        rw [Complex.add_re, Complex.zero_re] at h4
        have h5 : (inner ℂ ψ v).re = (inner ℂ v ψ).re := by
          rw [← inner_conj_symm, Complex.conj_re]
        linarith
      -- permutation invariance of the summands
      have hperm : ∀ a : Fin q, inner ℂ PΨ (prodVec (Function.update (fun _ : Fin q => ψ) a v)) =
          inner ℂ PΨ (L v) := by
        intro a
        set σ : Equiv.Perm (Fin q) := Equiv.swap a last
        have hPσ : permVec σ PΨ = PΨ := by
          rw [hPΨ, ← proj_permVec K hK σ, permVec_tpow]
        rw [← inner_permVec σ, hPσ, permVec_prodVec_update, hLapp]
        congr 3
        simp [σ, Equiv.swap_apply_left]
      have hsum : inner ℂ PΨ D = (q : ℂ) * inner ℂ PΨ (L v) := by
        rw [hDdef, inner_sum, Finset.sum_congr rfl (fun a _ => hperm a), Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsym : inner ℂ Ψ (proj K D) = inner ℂ PΨ D := by
        rw [hPΨ, hsymP]
      have hconj : (inner ℂ D PΨ).re = (inner ℂ PΨ D).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      -- assemble
      simp only [Complex.reCLM_apply, Complex.add_re]
      rw [hsym, hconj, hsum, inner_smul_left, ← inner_conj_symm, hχ' v]
      have hψv : (inner ℂ ψ v).re = 0 := by rw [← inner_conj_symm, Complex.conj_re]; exact htan
      simp only [map_sub, map_mul, map_neg, inner_conj_symm, Complex.conj_ofReal, map_ofNat,
        map_natCast]
      simp only [Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.neg_im, Complex.mul_im,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
        Complex.re_ofNat, Complex.im_ofNat, hψv]
      ring
