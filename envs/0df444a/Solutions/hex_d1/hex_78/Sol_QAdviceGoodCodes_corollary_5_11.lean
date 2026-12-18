-- Prove2me | solution 1 for QAdviceGoodCodes.corollary_5_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:03:51.789113+00:00
-- url     : https://prove2.me/submissions/e8396c0e-62fa-474e-b603-b2e11c3fee5b

import Mathlib
import Definitions.hex_6c.hex_5f.Def_QAdviceGoodCodes_Fourier

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open QAdviceGoodCodes Matrix
open scoped ComplexConjugate

namespace QAK

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem ringChar_neZero : NeZero (ringChar F) := ⟨CharP.char_ne_zero_of_finite F (ringChar F)⟩

theorem chr_eq_std (x : F) :
    chr x = (@ZMod.stdAddChar (ringChar F) ringChar_neZero) (ftr x) := by
  haveI := (ringChar_neZero : NeZero (ringChar F))
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rfl

theorem ftr_add (x y : F) : ftr (x + y) = ftr x + ftr y := by
  unfold ftr
  simp only [map_add]

theorem ftr_zero : ftr (0 : F) = 0 := by
  unfold ftr
  simp only [map_zero]

theorem ftr_neg (x : F) : ftr (-x) = -ftr x := by
  unfold ftr
  simp only [map_neg]

theorem chr_add (x y : F) : chr (x + y) = chr x * chr y := by
  haveI := (ringChar_neZero : NeZero (ringChar F))
  rw [chr_eq_std, chr_eq_std, chr_eq_std, ftr_add, AddChar.map_add_eq_mul]

theorem chr_zero : chr (0 : F) = 1 := by
  haveI := (ringChar_neZero : NeZero (ringChar F))
  rw [chr_eq_std, ftr_zero, AddChar.map_zero_eq_one]

theorem chr_conj (x : F) : conj (chr x) = chr (-x) := by
  haveI := (ringChar_neZero : NeZero (ringChar F))
  rw [chr_eq_std, chr_eq_std, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ftr_neg,
    AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem exists_chr_ne_one : ∃ a : F, chr a ≠ 1 := by
  haveI := (ringChar_neZero : NeZero (ringChar F))
  letI : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate F (one_ne_zero (α := F))
  refine ⟨b, ?_⟩
  rw [chr_eq_std]
  intro h
  rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := ringChar F))] at h
  have h2 := ZMod.injective_stdAddChar h
  apply hb
  rw [one_mul]
  exact h2

theorem chr_sum {ι : Type} (t : Finset ι) (a : ι → F) :
    chr (∑ i ∈ t, a i) = ∏ i ∈ t, chr (a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [chr_zero]
  | insert j t hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, chr_add, ih]

variable {s : ℕ}

theorem sdot_add_left (σ τ e : Fin s → F) : sdot (σ + τ) e = sdot σ e + sdot τ e := by
  unfold sdot; simp [add_mul, Finset.sum_add_distrib]

theorem sdot_sub_right (σ e e' : Fin s → F) : sdot σ (e - e') = sdot σ e - sdot σ e' := by
  unfold sdot; simp [mul_sub, Finset.sum_sub_distrib]

theorem sdot_single (j : Fin s) (a : F) (w : Fin s → F) : sdot (Pi.single j a) w = a * w j := by
  unfold sdot
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

open Classical in
theorem sum_chr_sdot (w : Fin s → F) :
    ∑ σ : Fin s → F, chr (sdot σ w) = if w = 0 then (Fintype.card (Fin s → F) : ℂ) else 0 := by
  split_ifs with hw
  · subst hw
    have : ∀ σ : Fin s → F, sdot σ 0 = 0 := fun σ => by simp [sdot]
    simp [this, chr_zero]
  · obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hw (funext h)
    obtain ⟨a, ha⟩ := exists_chr_ne_one (F := F)
    set τ : Fin s → F := Pi.single j (a / w j) with hτdef
    have hτ : sdot τ w = a := by rw [hτdef, sdot_single, div_mul_cancel₀ _ hj]
    set S := ∑ σ : Fin s → F, chr (sdot σ w) with hSdef
    have hS : S = S * chr a := by
      have h1 : ∑ σ, chr (sdot (σ + τ) w) = S :=
        Fintype.sum_equiv (Equiv.addRight τ) _ _ (fun σ => rfl)
      have h2 : ∑ σ, chr (sdot (σ + τ) w) = S * chr a := by
        rw [hSdef, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        rw [sdot_add_left, chr_add, hτ]
      exact h1.symm.trans h2
    have h3 : S * (1 - chr a) = 0 := by rw [mul_sub, mul_one, ← hS, sub_self]
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h).symm ha

theorem mul_conj_eq_norm_sq (z : ℂ) : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Parseval on one symbol `Σ = F^s`. -/
theorem parsevalSym (f : (Fin s → F) → ℂ) :
    ∑ σ, ‖fourierSym f σ‖ ^ 2 = ∑ e, ‖f e‖ ^ 2 := by
  have hQ : (Fintype.card (Fin s → F) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hc : ((Real.sqrt (Fintype.card (Fin s → F)) : ℝ) : ℂ)⁻¹ *
      ((Real.sqrt (Fintype.card (Fin s → F)) : ℝ) : ℂ)⁻¹ =
      ((Fintype.card (Fin s → F) : ℂ))⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast; rfl
  have key : (∑ σ, fourierSym f σ * conj (fourierSym f σ)) = ∑ e, f e * conj (f e) := by
    unfold fourierSym
    simp only [map_mul, map_inv₀, Complex.conj_ofReal, map_sum, chr_conj]
    have h1 : ∀ σ : Fin s → F,
        (((Real.sqrt (Fintype.card (Fin s → F)) : ℝ) : ℂ)⁻¹ * ∑ e, f e * chr (sdot σ e)) *
          (((Real.sqrt (Fintype.card (Fin s → F)) : ℝ) : ℂ)⁻¹ *
            ∑ e, conj (f e) * chr (-sdot σ e)) =
        ((Fintype.card (Fin s → F) : ℂ))⁻¹ *
          ∑ e, ∑ e', f e * conj (f e') * chr (sdot σ (e - e')) := by
      intro σ
      rw [← hc, show ∀ (c A B : ℂ), (c * A) * (c * B) = c * c * (A * B) from
        fun c A B => by ring, Finset.sum_mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun e' _ => ?_))
      rw [sdot_sub_right, sub_eq_add_neg, chr_add]; ring
    simp_rw [h1]
    have h2 : ∀ e e' : Fin s → F, ∑ σ : Fin s → F, f e * conj (f e') * chr (sdot σ (e - e')) =
        if e = e' then f e * conj (f e') * (Fintype.card (Fin s → F) : ℂ) else 0 := by
      intro e e'
      rw [← Finset.mul_sum, sum_chr_sdot]
      by_cases h : e = e'
      · rw [if_pos (sub_eq_zero.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (sub_eq_zero.mp h')), if_neg h, mul_zero]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h3 : ∀ e : Fin s → F, ∑ σ : Fin s → F, ∑ e' : Fin s → F,
        f e * conj (f e') * chr (sdot σ (e - e')) =
        f e * conj (f e) * (Fintype.card (Fin s → F) : ℂ) := by
      intro e
      rw [Finset.sum_comm]
      simp_rw [h2]
      rw [Finset.sum_ite_eq]
      simp
    simp_rw [h3]
    rw [← Finset.sum_mul, mul_comm, mul_assoc, mul_inv_cancel₀ hQ, mul_one]
  have key' : ((∑ σ, ‖fourierSym f σ‖ ^ 2 : ℝ) : ℂ) = ((∑ e, ‖f e‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_sum]
    simp_rw [← mul_conj_eq_norm_sq]
    exact key
  exact_mod_cast key'


theorem sqrt_pow' (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg x) n), ← pow_mul, mul_comm, pow_mul,
    Real.sq_sqrt hx]

/-- The Fourier transform of a product function is the product of the one-symbol transforms
(Fact 5.6, item 2). -/
theorem fourier_prod {n : ℕ} (f : Fin n → (Fin s → F) → ℂ) (e : Word (Fin n) s F) :
    QAdviceGoodCodes.fourier (fun x : Word (Fin n) s F => ∏ i, f i (x i)) e =
      ∏ i, fourierSym (f i) (e i) := by
  unfold QAdviceGoodCodes.fourier fourierSym
  have hw : ∀ x : Word (Fin n) s F, chr (wdot x e) = ∏ i, chr (sdot (e i) (x i)) := by
    intro x
    rw [← chr_sum]
    congr 1
    unfold wdot sdot
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  simp_rw [hw, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (σ : Fin s → F) => f i σ * chr (sdot (e i) σ)),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, sqrt_pow' _ (Nat.cast_nonneg _)]
  push_cast
  rw [inv_pow]

/-- Independence of the rows of `H ← Bias_{n,p,Σ}`. -/
theorem biasExp_prod {n : ℕ} (p : ℝ) (g : Fin n → ((Fin s → F) → Bool) → ℝ) :
    biasExp p (fun H : Fin n → (Fin s → F) → Bool => ∏ i, g i (H i)) =
      ∏ i, biasExp1 p (g i) := by
  unfold biasExp biasN biasExp1
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (G : (Fin s → F) → Bool) => biasW p G * g i G)]

theorem biasW_nonneg {Sg : Type} [Fintype Sg] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (G : Sg → Bool) : 0 ≤ biasW p G := by
  unfold biasW
  refine Finset.prod_nonneg (fun a _ => ?_)
  split_ifs <;> linarith

theorem sum_biasW {Sg : Type} [Fintype Sg] [DecidableEq Sg] (p : ℝ) :
    ∑ G : Sg → Bool, biasW p G = 1 := by
  unfold biasW
  rw [← Fintype.prod_sum (fun (a : Sg) (v : Bool) => if v then p else 1 - p)]
  simp

theorem biasExp1_mono {Sg : Type} [Fintype Sg] [DecidableEq Sg] (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (g h : (Sg → Bool) → ℝ) (hgh : ∀ G, g G ≤ h G) :
    biasExp1 p g ≤ biasExp1 p h := by
  unfold biasExp1
  exact Finset.sum_le_sum (fun G _ => mul_le_mul_of_nonneg_left (hgh G)
    (biasW_nonneg p hp0 hp1 G))

theorem biasExp1_nonneg {Sg : Type} [Fintype Sg] [DecidableEq Sg] (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (g : (Sg → Bool) → ℝ) (hg : ∀ G, 0 ≤ g G) : 0 ≤ biasExp1 p g := by
  unfold biasExp1
  exact Finset.sum_nonneg (fun G _ => mul_nonneg (biasW_nonneg p hp0 hp1 G) (hg G))

theorem biasExp1_const {Sg : Type} [Fintype Sg] [DecidableEq Sg] (p c : ℝ) :
    biasExp1 p (fun _ : Sg → Bool => c) = c := by
  unfold biasExp1
  rw [← Finset.sum_mul, sum_biasW, one_mul]

theorem biasExp1_sum {Sg ι : Type} [Fintype Sg] [DecidableEq Sg] [Fintype ι] (p : ℝ)
    (g : ι → (Sg → Bool) → ℝ) :
    biasExp1 p (fun G => ∑ k, g k G) = ∑ k, biasExp1 p (g k) := by
  unfold biasExp1
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem sum_norm_Wi_le (H : (Fin s → F) → Bool) (β : Bool) :
    ∑ e, ‖Wi H β e‖ ^ 2 ≤ 1 := by
  unfold Wi
  have : ∀ e : Fin s → F, ‖(if H e = β then ((Real.sqrt ((preimg H β).card : ℝ) : ℝ) : ℂ)⁻¹
      else 0)‖ ^ 2 = if H e = β then ((preimg H β).card : ℝ)⁻¹ else 0 := by
    intro e
    split_ifs
    · rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    · simp
  simp_rw [this]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun e => H e = β) = preimg H β := rfl
  rw [hcard]
  rcases Nat.eq_zero_or_pos (preimg H β).card with h | h
  · rw [h]; simp
  · rw [mul_inv_cancel₀ (by exact_mod_cast h.ne')]

/-- `GL(s, F)` moves any nonzero vector to any other one. -/
theorem exists_linEquiv_map (σ σ' : Fin s → F) (hσ : σ ≠ 0) (hσ' : σ' ≠ 0) :
    ∃ g : (Fin s → F) ≃ₗ[F] (Fin s → F), g σ = σ' := by
  let f : (F ∙ σ) ≃ₗ[F] (F ∙ σ') :=
    (LinearEquiv.toSpanNonzeroSingleton F _ σ hσ).symm ≪≫ₗ
      LinearEquiv.toSpanNonzeroSingleton F _ σ' hσ'
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g, ?_⟩
  have h1 := hg ⟨σ, Submodule.mem_span_singleton_self σ⟩
  have h2 : (LinearEquiv.toSpanNonzeroSingleton F _ σ hσ).symm
      ⟨σ, Submodule.mem_span_singleton_self σ⟩ = 1 := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.toSpanNonzeroSingleton_one]
  have h3 : f ⟨σ, Submodule.mem_span_singleton_self σ⟩ =
      ⟨σ', Submodule.mem_span_singleton_self σ'⟩ := by
    simp only [f, LinearEquiv.trans_apply, h2, LinearEquiv.toSpanNonzeroSingleton_one]
  rw [h3] at h1
  exact h1.symm

/-- A permutation `π` of `F^s` with `σ ⋅ π(z) = σ' ⋅ z` for all `z`. -/
theorem exists_perm_sdot (σ σ' : Fin s → F) (hσ : σ ≠ 0) (hσ' : σ' ≠ 0) :
    ∃ π : Equiv.Perm (Fin s → F), ∀ z, sdot σ (π z) = sdot σ' z := by
  obtain ⟨g, hg⟩ := exists_linEquiv_map σ σ' hσ hσ'
  let M := LinearMap.toMatrix' (g : (Fin s → F) →ₗ[F] (Fin s → F))
  let M' := LinearMap.toMatrix' (g.symm : (Fin s → F) →ₗ[F] (Fin s → F))
  have hMM' : M * M' = 1 := by
    simp only [M, M', ← LinearMap.toMatrix'_comp]
    rw [show ((g : (Fin s → F) →ₗ[F] (Fin s → F)) ∘ₗ (g.symm : (Fin s → F) →ₗ[F] (Fin s → F)))
      = LinearMap.id from by ext x; simp]
    exact LinearMap.toMatrix'_id
  have hM'M : M' * M = 1 := by
    simp only [M, M', ← LinearMap.toMatrix'_comp]
    rw [show ((g.symm : (Fin s → F) →ₗ[F] (Fin s → F)) ∘ₗ (g : (Fin s → F) →ₗ[F] (Fin s → F)))
      = LinearMap.id from by ext x; simp]
    exact LinearMap.toMatrix'_id
  let π : Equiv.Perm (Fin s → F) :=
    { toFun := fun z => M.transpose *ᵥ z
      invFun := fun z => M'.transpose *ᵥ z
      left_inv := fun z => by
        simp only [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hMM', Matrix.transpose_one,
          Matrix.one_mulVec]
      right_inv := fun z => by
        simp only [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hM'M, Matrix.transpose_one,
          Matrix.one_mulVec] }
  refine ⟨π, fun z => ?_⟩
  have hMσ : M *ᵥ σ = σ' := by
    simp only [M, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe, hg]
  show (∑ j, σ j * (M.transpose *ᵥ z) j) = ∑ j, σ' j * z j
  have : (∑ j, σ j * (M.transpose *ᵥ z) j) = σ ⬝ᵥ (M.transpose *ᵥ z) := rfl
  rw [this, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hMσ]
  rfl


/-- `Bias_{p,Σ}` is invariant under precomposition with a permutation (Claim 5.13). -/
theorem biasW_comp {Sg : Type} [Fintype Sg] (p : ℝ) (π : Equiv.Perm Sg) (G : Sg → Bool) :
    biasW p (G ∘ π) = biasW p G := by
  unfold biasW
  exact Equiv.prod_comp π (fun a => if G a then p else 1 - p)

theorem biasExp1_comp {Sg : Type} [Fintype Sg] [DecidableEq Sg] (p : ℝ) (π : Equiv.Perm Sg)
    (g : (Sg → Bool) → ℝ) :
    biasExp1 p (fun G => g (G ∘ π)) = biasExp1 p g := by
  unfold biasExp1
  let e : (Sg → Bool) ≃ (Sg → Bool) :=
    { toFun := fun G => G ∘ π
      invFun := fun G => G ∘ π.symm
      left_inv := fun G => by funext a; simp
      right_inv := fun G => by funext a; simp }
  exact Fintype.sum_equiv e _ _ (fun G => by
    show biasW p G * g (G ∘ π) = biasW p (G ∘ π) * g (G ∘ π)
    rw [biasW_comp])

theorem card_preimg_comp (π : Equiv.Perm (Fin s → F)) (H : (Fin s → F) → Bool) (b : Bool) :
    (preimg (H ∘ π) b).card = (preimg H b).card := by
  unfold preimg
  exact Finset.card_equiv π (fun i => by simp)

theorem Wi_comp (π : Equiv.Perm (Fin s → F)) (H : (Fin s → F) → Bool) (b : Bool)
    (e : Fin s → F) : Wi H b (π e) = Wi (H ∘ π) b e := by
  unfold Wi
  rw [card_preimg_comp]
  rfl

theorem fourierSym_perm (σ σ' : Fin s → F) (π : Equiv.Perm (Fin s → F))
    (hπ : ∀ z, sdot σ (π z) = sdot σ' z) (f : (Fin s → F) → ℂ) :
    fourierSym f σ = fourierSym (fun e => f (π e)) σ' := by
  unfold fourierSym
  congr 1
  exact Fintype.sum_equiv π.symm _ _ (fun e => by
    show f e * chr (sdot σ e) = f (π (π.symm e)) * chr (sdot σ' (π.symm e))
    rw [← hπ (π.symm e), Equiv.apply_symm_apply])

/-- `E_{H ← Bias_{p,Σ}}[𝟙{H(e) = b}] = Pr[H(e) = b]`. -/
theorem biasExp1_indicator {Sg : Type} [Fintype Sg] [DecidableEq Sg] (p : ℝ) (e : Sg) (b : Bool) :
    ∑ G : Sg → Bool, biasW p G * (if G e = b then 1 else 0) = (if b then p else 1 - p) := by
  have h1 : ∀ G : Sg → Bool, biasW p G * (if G e = b then 1 else 0) =
      ∏ a, ((if G a then p else 1 - p) * (if a = e then (if G a = b then 1 else 0) else 1)) := by
    intro G
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ e]
    simp [biasW]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun a (v : Bool) =>
    (if v then p else 1 - p) * (if a = e then (if v = b then 1 else 0) else 1))]
  rw [Finset.prod_eq_single e]
  · cases b <;> simp
  · intro a _ ha; simp [ha]
  · simp

theorem norm_fourierSym_zero (H : (Fin s → F) → Bool) (b : Bool) :
    ‖fourierSym (Wi H b) 0‖ ^ 2 =
      ((preimg H b).card : ℝ) / (Fintype.card (Fin s → F) : ℝ) := by
  unfold fourierSym
  have hsd : ∀ e : Fin s → F, sdot 0 e = 0 := fun e => by simp [sdot]
  simp_rw [hsd, chr_zero, mul_one]
  have hsum : ∑ e, Wi H b e = ((preimg H b).card : ℂ) *
      ((Real.sqrt ((preimg H b).card : ℝ) : ℝ) : ℂ)⁻¹ := by
    unfold Wi
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hsum]
  set t := (preimg H b).card
  set N := Fintype.card (Fin s → F)
  have hN : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  have : ((Real.sqrt (N : ℝ) : ℝ) : ℂ)⁻¹ * ((t : ℂ) * ((Real.sqrt (t : ℝ) : ℝ) : ℂ)⁻¹) =
      (((Real.sqrt (N : ℝ))⁻¹ * (t * (Real.sqrt (t : ℝ))⁻¹) : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rcases Nat.eq_zero_or_pos t with ht | ht
  · rw [ht]; simp
  · have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hN.le, Real.sq_sqrt ht'.le]
    field_simp


theorem claim514_zero (p : ℝ) (β : Bool) :
    biasExp1 p (fun Hi : (Fin s → F) → Bool => ‖fourierSym (Wi Hi β) 0‖ ^ 2) =
      (if β then p else 1 - p) := by
  simp_rw [norm_fourierSym_zero]
  unfold biasExp1
  have hN : (0 : ℝ) < Fintype.card (Fin s → F) := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ G : (Fin s → F) → Bool, biasW p G *
      (((preimg G β).card : ℝ) / (Fintype.card (Fin s → F) : ℝ)) =
      (Fintype.card (Fin s → F) : ℝ)⁻¹ *
        ∑ e, biasW p G * (if G e = β then 1 else 0) := by
    intro G
    rw [← Finset.mul_sum, Finset.sum_boole]
    unfold preimg
    field_simp
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [biasExp1_indicator]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem claim514_sym (p : ℝ) (β : Bool) (σ σ' : Fin s → F) (hσ : σ ≠ 0) (hσ' : σ' ≠ 0) :
    biasExp1 p (fun Hi : (Fin s → F) → Bool => ‖fourierSym (Wi Hi β) σ‖ ^ 2) =
      biasExp1 p (fun Hi : (Fin s → F) → Bool => ‖fourierSym (Wi Hi β) σ'‖ ^ 2) := by
  obtain ⟨π, hπ⟩ := exists_perm_sdot σ σ' hσ hσ'
  have h1 : ∀ H : (Fin s → F) → Bool,
      ‖fourierSym (Wi H β) σ‖ ^ 2 = ‖fourierSym (Wi (H ∘ π) β) σ'‖ ^ 2 := by
    intro H
    rw [fourierSym_perm σ σ' π hπ]
    congr 3
    funext e
    exact Wi_comp π H β e
  simp_rw [h1]
  exact biasExp1_comp p π (fun H => ‖fourierSym (Wi H β) σ'‖ ^ 2)

/-- `E|Ŵ_i(σ)|² ≤ 𝒟_{p,b}(σ)` for every symbol `σ`. -/
theorem coord_bound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : 1 ≤ s) (β : Bool)
    (σ : Fin s → F) :
    biasExp1 p (fun Hi : (Fin s → F) → Bool => ‖fourierSym (Wi Hi β) σ‖ ^ 2) ≤
      errDens p β σ := by
  by_cases hσ : σ = 0
  · subst hσ
    rw [claim514_zero]
    unfold errDens
    rw [if_pos rfl]
  · set E : (Fin s → F) → ℝ := fun τ =>
      biasExp1 p (fun Hi : (Fin s → F) → Bool => ‖fourierSym (Wi Hi β) τ‖ ^ 2) with hEdef
    have htot : ∑ τ, E τ ≤ 1 := by
      rw [hEdef]
      simp only
      rw [← biasExp1_sum]
      simp_rw [parsevalSym]
      calc biasExp1 p (fun G => ∑ e, ‖Wi G β e‖ ^ 2) ≤ biasExp1 p (fun _ : (Fin s → F) → Bool => 1) :=
            biasExp1_mono p hp0 hp1 _ _ (fun G => sum_norm_Wi_le G β)
        _ = 1 := biasExp1_const p 1
    have hsplit : ∑ τ, E τ = E 0 + ((Fintype.card (Fin s → F) : ℝ) - 1) * E σ := by
      rw [← Finset.add_sum_erase Finset.univ E (Finset.mem_univ 0)]
      congr 1
      rw [Finset.sum_congr rfl (fun τ hτ => claim514_sym p β τ σ (Finset.ne_of_mem_erase hτ) hσ)]
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
        nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    have hE0 : E 0 = if β then p else 1 - p := claim514_zero p β
    have hQ : (1 : ℝ) < Fintype.card (Fin s → F) := by
      have h2 : 2 ≤ Fintype.card (Fin s → F) := by
        rw [Fintype.card_fun, Fintype.card_fin]
        calc 2 ≤ Fintype.card F := by
              have := Fintype.one_lt_card (α := F); omega
          _ = Fintype.card F ^ 1 := (pow_one _).symm
          _ ≤ Fintype.card F ^ s := Nat.pow_le_pow_right Fintype.card_pos hs
      exact_mod_cast h2
    unfold errDens
    rw [if_neg hσ, le_div_iff₀ (by linarith)]
    have : ((Fintype.card (Fin s → F) : ℝ) - 1) * E σ ≤ 1 - (if β then p else 1 - p) := by
      linarith
    calc E σ * ((Fintype.card (Fin s → F) : ℝ) - 1)
        = ((Fintype.card (Fin s → F) : ℝ) - 1) * E σ := by ring
      _ ≤ 1 - (if β then p else 1 - p) := this
      _ = (if β then 1 - p else p) := by split_ifs <;> ring


variable {n : ℕ}

theorem chr_mul_chr_neg (x : F) : chr x * chr (-x) = 1 := by
  rw [← chr_add, add_neg_cancel, chr_zero]

theorem chr_ne_zero (x : F) : chr x ≠ 0 := by
  intro h
  have := chr_mul_chr_neg x
  rw [h, zero_mul] at this
  exact zero_ne_one this


theorem wdot_comm (x y : Word (Fin n) s F) : wdot x y = wdot y x := by
  unfold wdot; simp [mul_comm]

theorem wdot_add_left (x y z : Word (Fin n) s F) : wdot (x + y) z = wdot x z + wdot y z := by
  unfold wdot; simp [add_mul, Finset.sum_add_distrib]

theorem wdot_smul_left (a : F) (x z : Word (Fin n) s F) : wdot (a • x) z = a * wdot x z := by
  unfold wdot; simp [mul_assoc, Finset.mul_sum]

theorem wdot_neg_left (x z : Word (Fin n) s F) : wdot (-x) z = -wdot x z := by
  unfold wdot; simp [Finset.sum_neg_distrib]

theorem wdot_sub_left (x y z : Word (Fin n) s F) : wdot (x - y) z = wdot x z - wdot y z := by
  rw [sub_eq_add_neg, wdot_add_left, wdot_neg_left, ← sub_eq_add_neg]

theorem wdot_zero_left (z : Word (Fin n) s F) : wdot 0 z = 0 := by
  unfold wdot; simp

theorem ncard_eq_card_filter {α : Type} [Fintype α] (S : Set α) [DecidablePred (· ∈ S)] :
    S.ncard = (Finset.univ.filter (· ∈ S)).card := by
  rw [← Set.ncard_coe_finset]; congr; ext; simp

open Classical in
theorem sum_chr_mem (C : Submodule F (Word (Fin n) s F)) (z : Word (Fin n) s F) :
    ∑ x, (if x ∈ C then chr (wdot x z) else 0) =
      if z ∈ dual (C : Set (Word (Fin n) s F)) then ((C : Set (Word (Fin n) s F)).ncard : ℂ)
      else 0 := by
  split_ifs with hz
  · have : ∀ x, (if x ∈ C then chr (wdot x z) else 0) = if x ∈ C then (1 : ℂ) else 0 := by
      intro x
      split_ifs with hx
      · rw [wdot_comm, hz x hx, chr_zero]
      · rfl
    rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_boole, ncard_eq_card_filter]
    rfl
  · have hz' : ∃ c ∈ C, wdot z c ≠ 0 := by
      by_contra h
      push_neg at h
      exact hz h
    obtain ⟨c, hc, hcz⟩ := hz'
    obtain ⟨a, ha⟩ := exists_chr_ne_one (F := F)
    set c' : Word (Fin n) s F := (a / wdot z c) • c with hc'def
    have hc' : c' ∈ C := C.smul_mem _ hc
    have hc'z : wdot c' z = a := by
      rw [hc'def, wdot_smul_left, wdot_comm c z, div_mul_cancel₀ _ hcz]
    set S := ∑ x, (if x ∈ C then chr (wdot x z) else 0) with hSdef
    have hS : S = S * chr a := by
      have h1 : ∑ x, (if x + c' ∈ C then chr (wdot (x + c') z) else 0) = S :=
        Fintype.sum_equiv (Equiv.addRight c') _ _ (fun x => rfl)
      have h2 : ∑ x, (if x + c' ∈ C then chr (wdot (x + c') z) else 0) = S * chr a := by
        rw [hSdef, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [C.add_mem_iff_left hc']
        split_ifs
        · rw [wdot_add_left, chr_add, hc'z]
        · rw [zero_mul]
      exact h1.symm.trans h2
    have h3 : S * (1 - chr a) = 0 := by
      rw [mul_sub, mul_one, ← hS, sub_self]
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h).symm ha


theorem wdot_single (z : Word (Fin n) s F) (i : Fin n) (j : Fin s) :
    wdot z (Pi.single i (Pi.single j 1)) = z i j := by
  unfold wdot
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro b _ hb; simp [hb]
  · simp

theorem mem_dual_univ_iff (z : Word (Fin n) s F) :
    z ∈ dual ((⊤ : Submodule F (Word (Fin n) s F)) : Set (Word (Fin n) s F)) ↔ z = 0 := by
  constructor
  · intro h
    funext i j
    have := h (Pi.single i (Pi.single j 1)) (Submodule.mem_top)
    rw [wdot_single] at this
    simpa using this
  · rintro rfl c _
    exact wdot_zero_left c

open Classical in
theorem sum_chr_all (z : Word (Fin n) s F) :
    ∑ x, chr (wdot x z) =
      if z = 0 then (Fintype.card (Word (Fin n) s F) : ℂ) else 0 := by
  have h := sum_chr_mem (⊤ : Submodule F (Word (Fin n) s F)) z
  simp only [Submodule.mem_top, if_true] at h
  rw [h]
  by_cases hz : z = 0
  · rw [if_pos ((mem_dual_univ_iff z).mpr hz), if_pos hz]
    simp [Set.ncard_univ, Nat.card_eq_fintype_card]
  · rw [if_neg (fun h' => hz ((mem_dual_univ_iff z).mp h')), if_neg hz]

open Classical in
theorem sum_chr_all' (w : Word (Fin n) s F) :
    ∑ z, chr (wdot w z) =
      if w = 0 then (Fintype.card (Word (Fin n) s F) : ℂ) else 0 := by
  simp_rw [wdot_comm w]
  exact sum_chr_all w

open Classical in
theorem card_mul_card_dual (C : Submodule F (Word (Fin n) s F)) :
    ((C : Set (Word (Fin n) s F)).ncard : ℂ) * ((dual (C : Set (Word (Fin n) s F))).ncard : ℂ) =
      (Fintype.card (Word (Fin n) s F) : ℂ) := by
  have h1 : ∑ z, ∑ x, (if x ∈ C then chr (wdot x z) else 0) =
      ((C : Set (Word (Fin n) s F)).ncard : ℂ) * ((dual (C : Set (Word (Fin n) s F))).ncard : ℂ) := by
    simp_rw [sum_chr_mem C]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
      ncard_eq_card_filter (dual (C : Set (Word (Fin n) s F)))]
  have h2 : ∑ z, ∑ x, (if x ∈ C then chr (wdot x z) else 0) =
      (Fintype.card (Word (Fin n) s F) : ℂ) := by
    rw [Finset.sum_comm]
    have : ∀ x : Word (Fin n) s F, (∑ z, (if x ∈ C then chr (wdot x z) else 0)) =
        if x = 0 then (Fintype.card (Word (Fin n) s F) : ℂ) else 0 := by
      intro x
      by_cases hx : x ∈ C
      · simp only [hx, if_true]
        simp_rw [wdot_comm x]
        exact sum_chr_all x
      · simp only [hx, if_false, Finset.sum_const_zero]
        rw [if_neg]
        rintro rfl
        exact hx C.zero_mem
    simp_rw [this]
    simp
  rw [← h1, h2]

theorem sqrtN_inv_mul_self :
    ((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ)⁻¹ *
      ((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ)⁻¹ =
      ((Fintype.card (Word (Fin n) s F) : ℂ))⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  push_cast
  rfl

open Classical in
theorem invFourier_fourier (f : Word (Fin n) s F → ℂ) : invFourier (QAdviceGoodCodes.fourier f) = f := by
  funext x
  unfold invFourier QAdviceGoodCodes.fourier
  have hNpos : (Fintype.card (Word (Fin n) s F) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Word (Fin n) s F)).ne'
  have step : ∑ z, ((((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ)⁻¹ *
        ∑ y, f y * chr (wdot y z)) * chr (-(wdot x z))) =
      ((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ)⁻¹ *
        ∑ y, f y * ∑ z, chr (wdot (y - x) z) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => ?_))
    rw [wdot_sub_left, sub_eq_add_neg, chr_add]
    ring
  rw [step, ← mul_assoc, sqrtN_inv_mul_self]
  simp_rw [sum_chr_all', sub_eq_zero]
  rw [Finset.sum_eq_single x]
  · rw [if_pos rfl]; field_simp
  · intro b _ hb; rw [if_neg hb, mul_zero]
  · simp

open Classical in
theorem fourier_invFourier (g : Word (Fin n) s F → ℂ) : QAdviceGoodCodes.fourier (invFourier g) = g := by
  funext x
  unfold invFourier QAdviceGoodCodes.fourier
  have hNpos : (Fintype.card (Word (Fin n) s F) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Word (Fin n) s F)).ne'
  have step : ∑ z, ((((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ)⁻¹ *
        ∑ y, g y * chr (-(wdot z y))) * chr (wdot z x)) =
      ((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ)⁻¹ *
        ∑ y, g y * ∑ z, chr (wdot (x - y) z) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => ?_))
    rw [wdot_sub_left, wdot_comm x z, wdot_comm y z, sub_eq_add_neg, chr_add]
    ring
  rw [step, ← mul_assoc, sqrtN_inv_mul_self]
  simp_rw [sum_chr_all', sub_eq_zero]
  rw [Finset.sum_eq_single x]
  · rw [if_pos rfl]; field_simp
  · intro b _ hb; rw [if_neg (Ne.symm hb), mul_zero]
  · simp


theorem ncard_pos_of_zero_mem (S : Set (Word (Fin n) s F)) (h : (0 : Word (Fin n) s F) ∈ S) :
    0 < S.ncard :=
  (Set.ncard_pos (Set.toFinite S)).mpr ⟨0, h⟩

theorem zero_mem_dual (S : Set (Word (Fin n) s F)) : (0 : Word (Fin n) s F) ∈ dual S :=
  fun c _ => wdot_zero_left c

open Classical in
theorem fourier_codeInd (C : Submodule F (Word (Fin n) s F)) :
    QAdviceGoodCodes.fourier (codeInd (C : Set (Word (Fin n) s F))) =
      codeInd (dual (C : Set (Word (Fin n) s F))) := by
  funext z
  have hc := ncard_pos_of_zero_mem (C : Set (Word (Fin n) s F)) C.zero_mem
  have hd := ncard_pos_of_zero_mem _ (zero_mem_dual (C : Set (Word (Fin n) s F)))
  have hcd := card_mul_card_dual C
  set c := (C : Set (Word (Fin n) s F)).ncard with hcdef
  set d := (dual (C : Set (Word (Fin n) s F))).ncard with hddef
  set N := Fintype.card (Word (Fin n) s F) with hNdef
  have hcdN : (c : ℝ) * d = N := by exact_mod_cast hcd
  unfold QAdviceGoodCodes.fourier codeInd
  have hpt : ∀ x : Word (Fin n) s F,
      (if x ∈ (C : Set (Word (Fin n) s F)) then ((Real.sqrt (c : ℝ) : ℝ) : ℂ)⁻¹ else 0) *
        chr (wdot x z) =
      ((Real.sqrt (c : ℝ) : ℝ) : ℂ)⁻¹ * (if x ∈ C then chr (wdot x z) else 0) := by
    intro x
    by_cases hx : x ∈ C
    · rw [if_pos (show x ∈ (C : Set (Word (Fin n) s F)) from hx), if_pos hx]
    · rw [if_neg (show x ∉ (C : Set (Word (Fin n) s F)) from hx), if_neg hx]; ring
  rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum, sum_chr_mem C]
  by_cases hz : z ∈ dual (C : Set (Word (Fin n) s F))
  · rw [if_pos hz, if_pos hz]
    have key : (Real.sqrt (N : ℝ))⁻¹ * ((Real.sqrt (c : ℝ))⁻¹ * (c : ℝ)) =
        (Real.sqrt (d : ℝ))⁻¹ := by
      have hc' : (0 : ℝ) < c := by exact_mod_cast hc
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      rw [← hcdN, Real.sqrt_mul hc'.le, mul_inv]
      have hsc : Real.sqrt (c : ℝ) * Real.sqrt (c : ℝ) = c := Real.mul_self_sqrt hc'.le
      have hsc0 : Real.sqrt (c : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hc').ne'
      have hsd0 : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd').ne'
      field_simp
      rw [Real.sq_sqrt hc'.le]
    have := congrArg (fun r : ℝ => (r : ℂ)) key
    push_cast at this
    exact this
  · rw [if_neg hz, if_neg hz, mul_zero, mul_zero]


open Classical in
theorem lemma517 {n : ℕ} (hs : 1 ≤ s)
    (C : Submodule F (Word (Fin n) s F)) (Dec : Word (Fin n) s F → Word (Fin n) s F)
    (S : Set (Fin n → Bool)) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (μ : ℕ → ℝ)
    (hgood : IsGood (C : Set (Word (Fin n) s F)) Dec p μ S) :
    ∀ lam : ℕ, ∀ b ∈ S,
      biasExp p (fun H : Fin n → (Fin s → F) → Bool =>
        ∑ e, if e ∈ badSet (C : Set (Word (Fin n) s F)) Dec then
          ‖QAdviceGoodCodes.fourier (WHb H b) e‖ ^ 2 else 0)
        ≤ μ lam := by
  intro lam b hb
  have step1 : biasExp p (fun H : Fin n → (Fin s → F) → Bool =>
        ∑ e, if e ∈ badSet (C : Set (Word (Fin n) s F)) Dec then
          ‖QAdviceGoodCodes.fourier (WHb H b) e‖ ^ 2 else 0) =
      ∑ e, if e ∈ badSet (C : Set (Word (Fin n) s F)) Dec then
        ∏ i, biasExp1 p (fun Hi : (Fin s → F) → Bool => ‖fourierSym (Wi Hi (b i)) (e i)‖ ^ 2)
        else 0 := by
    unfold biasExp
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    split_ifs with he
    · have hprod := biasExp_prod p (fun i (Hi : (Fin s → F) → Bool) =>
        ‖fourierSym (Wi Hi (b i)) (e i)‖ ^ 2)
      try simp only at hprod
      rw [← hprod]
      unfold biasExp
      refine Finset.sum_congr rfl (fun H _ => ?_)
      congr 1
      have hW : WHb H b = fun x : Word (Fin n) s F => ∏ i, Wi (H i) (b i) (x i) := rfl
      rw [hW, fourier_prod, norm_prod, ← Finset.prod_pow]
    · simp
  rw [step1]
  calc (∑ e, if e ∈ badSet (C : Set (Word (Fin n) s F)) Dec then
        ∏ i, biasExp1 p (fun Hi : (Fin s → F) → Bool => ‖fourierSym (Wi Hi (b i)) (e i)‖ ^ 2)
        else 0)
      ≤ ∑ e, if e ∈ badSet (C : Set (Word (Fin n) s F)) Dec then
          ∏ i, errDens p (b i) (e i) else 0 := by
        refine Finset.sum_le_sum (fun e _ => ?_)
        split_ifs
        · exact Finset.prod_le_prod
            (fun i _ => biasExp1_nonneg p hp0 hp1 _ (fun G => sq_nonneg _))
            (fun i _ => coord_bound p hp0 hp1 hs (b i) (e i))
        · exact le_rfl
    _ = errPr p b (badSet (C : Set (Word (Fin n) s F)) Dec) := by
        unfold errPr
        rfl
    _ ≤ μ lam := hgood lam b hb


theorem wdot_sub_right (x z z' : Word (Fin n) s F) : wdot x (z - z') = wdot x z - wdot x z' := by
  rw [wdot_comm, wdot_sub_left, wdot_comm z x, wdot_comm z' x]

theorem wdot_add_right (x z z' : Word (Fin n) s F) : wdot x (z + z') = wdot x z + wdot x z' := by
  rw [wdot_comm, wdot_add_left, wdot_comm z x, wdot_comm z' x]

theorem sqrtN_mul_inv :
    ((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ) *
      ((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ)⁻¹ = 1 := by
  apply mul_inv_cancel₀
  have : (0 : ℝ) < Real.sqrt (Fintype.card (Word (Fin n) s F)) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  exact_mod_cast this.ne'

/-- Parseval's equality on `Σ^n` (Fact 5.6, item 1). -/
theorem parseval (f : Word (Fin n) s F → ℂ) :
    ∑ z, ‖QAdviceGoodCodes.fourier f z‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := by
  have hQ : (Fintype.card (Word (Fin n) s F) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  have key : (∑ z, QAdviceGoodCodes.fourier f z * conj (QAdviceGoodCodes.fourier f z)) =
      ∑ x, f x * conj (f x) := by
    unfold QAdviceGoodCodes.fourier
    simp only [map_mul, map_inv₀, Complex.conj_ofReal, map_sum, chr_conj]
    have h1 : ∀ z : Word (Fin n) s F,
        (((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ)⁻¹ * ∑ x, f x * chr (wdot x z)) *
          (((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ)⁻¹ *
            ∑ x, conj (f x) * chr (-wdot x z)) =
        ((Fintype.card (Word (Fin n) s F) : ℂ))⁻¹ *
          ∑ x, ∑ y, f x * conj (f y) * chr (wdot (x - y) z) := by
      intro z
      rw [← sqrtN_inv_mul_self, show ∀ (c A B : ℂ), (c * A) * (c * B) = c * c * (A * B) from
        fun c A B => by ring, Finset.sum_mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
      rw [wdot_sub_left, sub_eq_add_neg, chr_add]; ring
    simp_rw [h1]
    have h2 : ∀ x y : Word (Fin n) s F, ∑ z : Word (Fin n) s F,
        f x * conj (f y) * chr (wdot (x - y) z) =
        if x = y then f x * conj (f y) * (Fintype.card (Word (Fin n) s F) : ℂ) else 0 := by
      intro x y
      rw [← Finset.mul_sum, sum_chr_all']
      by_cases h : x = y
      · rw [if_pos (sub_eq_zero.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (sub_eq_zero.mp h')), if_neg h, mul_zero]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h3 : ∀ x : Word (Fin n) s F, ∑ z : Word (Fin n) s F, ∑ y : Word (Fin n) s F,
        f x * conj (f y) * chr (wdot (x - y) z) =
        f x * conj (f x) * (Fintype.card (Word (Fin n) s F) : ℂ) := by
      intro x
      rw [Finset.sum_comm]
      simp_rw [h2]
      rw [Finset.sum_ite_eq]
      simp
    simp_rw [h3]
    rw [← Finset.sum_mul, mul_comm, mul_assoc, mul_inv_cancel₀ hQ, mul_one]
  have key' : ((∑ z, ‖QAdviceGoodCodes.fourier f z‖ ^ 2 : ℝ) : ℂ) =
      ((∑ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_sum]
    simp_rw [← mul_conj_eq_norm_sq]
    exact key
  exact_mod_cast key'

/-- Convolution theorem: `(g ⋆ h)^ = |Σ|^{n/2} ĝ ĥ`. -/
theorem fourier_conv (g h : Word (Fin n) s F → ℂ) (z : Word (Fin n) s F) :
    QAdviceGoodCodes.fourier (conv g h) z =
      ((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ) *
        (QAdviceGoodCodes.fourier g z * QAdviceGoodCodes.fourier h z) := by
  unfold QAdviceGoodCodes.fourier conv
  have inner : ∀ y : Word (Fin n) s F, ∑ x, h (x - y) * chr (wdot x z) =
      chr (wdot y z) * ∑ w, h w * chr (wdot w z) := by
    intro y
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.subRight y) _ _ (fun x => by
      show h (x - y) * chr (wdot x z) = chr (wdot y z) * (h (x - y) * chr (wdot (x - y) z))
      rw [wdot_sub_left, sub_eq_add_neg (wdot x z), chr_add]
      have := chr_mul_chr_neg (wdot y z)
      linear_combination (-(h (x - y) * chr (wdot x z))) * this)
  have lhs : ∑ x, (∑ y, g y * h (x - y)) * chr (wdot x z) =
      (∑ y, g y * chr (wdot y z)) * ∑ w, h w * chr (wdot w z) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have := inner y
    calc ∑ x, g y * h (x - y) * chr (wdot x z) = g y * ∑ x, h (x - y) * chr (wdot x z) := by
          rw [Finset.mul_sum]; simp_rw [mul_assoc]
      _ = _ := by rw [this]; ring
  rw [lhs]
  have hc := sqrtN_mul_inv (F := F) (n := n) (s := s)
  linear_combination (-(((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ)⁻¹ *
    (∑ y, g y * chr (wdot y z)) * ∑ w, h w * chr (wdot w z))) * hc

/-- `(f · k)^ = |Σ|^{−n/2} (f̂ ⋆ k̂)`. -/
theorem fourier_mul (f k : Word (Fin n) s F → ℂ) (z : Word (Fin n) s F) :
    QAdviceGoodCodes.fourier (fun x => f x * k x) z =
      ((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ)⁻¹ *
        conv (QAdviceGoodCodes.fourier f) (QAdviceGoodCodes.fourier k) z := by
  have hQ : (Fintype.card (Word (Fin n) s F) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  have hconv : conv (QAdviceGoodCodes.fourier f) (QAdviceGoodCodes.fourier k) z =
      ∑ a, f a * k a * chr (wdot a z) := by
    unfold conv QAdviceGoodCodes.fourier
    have h1 : ∀ u : Word (Fin n) s F,
        (((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ)⁻¹ * ∑ a, f a * chr (wdot a u)) *
          (((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ)⁻¹ *
            ∑ b, k b * chr (wdot b (z - u))) =
        ((Fintype.card (Word (Fin n) s F) : ℂ))⁻¹ *
          ∑ a, ∑ b, f a * k b * chr (wdot b z) * chr (wdot (a - b) u) := by
      intro u
      rw [← sqrtN_inv_mul_self, show ∀ (c A B : ℂ), (c * A) * (c * B) = c * c * (A * B) from
        fun c A B => by ring, Finset.sum_mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      rw [wdot_sub_right, wdot_sub_left, sub_eq_add_neg, sub_eq_add_neg, chr_add, chr_add]
      ring
    simp_rw [h1]
    have h2 : ∀ a b : Word (Fin n) s F, ∑ u : Word (Fin n) s F,
        f a * k b * chr (wdot b z) * chr (wdot (a - b) u) =
        if a = b then f a * k b * chr (wdot b z) * (Fintype.card (Word (Fin n) s F) : ℂ)
        else 0 := by
      intro a b
      rw [← Finset.mul_sum, sum_chr_all']
      by_cases h : a = b
      · rw [if_pos (sub_eq_zero.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (sub_eq_zero.mp h')), if_neg h, mul_zero]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h3 : ∀ a : Word (Fin n) s F, ∑ u : Word (Fin n) s F, ∑ b : Word (Fin n) s F,
        f a * k b * chr (wdot b z) * chr (wdot (a - b) u) =
        f a * k a * chr (wdot a z) * (Fintype.card (Word (Fin n) s F) : ℂ) := by
      intro a
      rw [Finset.sum_comm]
      simp_rw [h2]
      rw [Finset.sum_ite_eq]
      simp
    simp_rw [h3]
    rw [← Finset.sum_mul, mul_comm, mul_assoc, mul_inv_cancel₀ hQ, mul_one]
  rw [hconv]
  unfold QAdviceGoodCodes.fourier
  rfl


open Classical in
theorem fourier_Bfun (C : Set (Word (Fin n) s F)) (Dec : Word (Fin n) s F → Word (Fin n) s F)
    (w : Word (Fin n) s F) :
    QAdviceGoodCodes.fourier (Bfun C Dec) w = if w ∈ badSet C Dec then 1 else 0 := by
  unfold Bfun
  rw [fourier_invFourier]

open Classical in
/-- Claim 5.19. -/
theorem claim519 (C : Submodule F (Word (Fin n) s F)) (Dec : Word (Fin n) s F → Word (Fin n) s F)
    (H : Fin n → (Fin s → F) → Bool) (b : Fin n → Bool) :
    ∑ z, ‖∑ u, ∑ e, if u ∈ dual (C : Set (Word (Fin n) s F)) ∧
        e ∈ badSet (C : Set (Word (Fin n) s F)) Dec ∧ u + e = z
      then QAdviceGoodCodes.fourier (codeInd (C : Set (Word (Fin n) s F))) u *
        QAdviceGoodCodes.fourier (WHb H b) e else 0‖ ^ 2 =
    ∑ z, ‖codeInd (C : Set (Word (Fin n) s F)) z *
      conv (Bfun (C : Set (Word (Fin n) s F)) Dec) (WHb H b) z‖ ^ 2 := by
  set V := codeInd (C : Set (Word (Fin n) s F)) with hV
  set B := Bfun (C : Set (Word (Fin n) s F)) Dec with hB
  set W := WHb H b with hW
  have hVhat : QAdviceGoodCodes.fourier V = codeInd (dual (C : Set (Word (Fin n) s F))) :=
    fourier_codeInd C
  have hK : ∀ z, (∑ u, ∑ e, if u ∈ dual (C : Set (Word (Fin n) s F)) ∧
        e ∈ badSet (C : Set (Word (Fin n) s F)) Dec ∧ u + e = z
      then QAdviceGoodCodes.fourier V u * QAdviceGoodCodes.fourier W e else 0) =
      QAdviceGoodCodes.fourier (fun x => V x * conv B W x) z := by
    intro z
    rw [fourier_mul]
    have hc : ∀ w, QAdviceGoodCodes.fourier (fun x => conv B W x) w =
        ((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ) *
          ((if w ∈ badSet (C : Set (Word (Fin n) s F)) Dec then 1 else 0) *
            QAdviceGoodCodes.fourier W w) := by
      intro w
      rw [show (fun x => conv B W x) = conv B W from rfl, fourier_conv, hB, fourier_Bfun]
    rw [show conv (QAdviceGoodCodes.fourier V) (QAdviceGoodCodes.fourier (fun x => conv B W x)) z
      = ∑ u, QAdviceGoodCodes.fourier V u *
          QAdviceGoodCodes.fourier (fun x => conv B W x) (z - u) from rfl]
    simp_rw [hc]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_eq_single (z - u)]
    · by_cases hu : u ∈ dual (C : Set (Word (Fin n) s F))
      · by_cases hzu : z - u ∈ badSet (C : Set (Word (Fin n) s F)) Dec
        · rw [if_pos ⟨hu, hzu, by abel⟩, if_pos hzu]
          have := sqrtN_mul_inv (F := F) (n := n) (s := s)
          linear_combination (-(QAdviceGoodCodes.fourier V u *
            QAdviceGoodCodes.fourier W (z - u))) * this
        · rw [if_neg (fun h => hzu h.2.1), if_neg hzu]
          ring
      · rw [if_neg (fun h => hu h.1)]
        have : QAdviceGoodCodes.fourier V u = 0 := by
          rw [hVhat]
          unfold codeInd
          rw [if_neg hu]
        rw [this]
        ring
    · intro e _ he
      rw [if_neg]
      rintro ⟨_, _, h3⟩
      exact he (by rw [← h3]; abel)
    · simp
  simp_rw [hK]
  exact parseval _


/-- Translating every row of `H` by the corresponding coordinate of `d`. -/
def shiftH (H : Fin n → (Fin s → F) → Bool) (d : Word (Fin n) s F) :
    Fin n → (Fin s → F) → Bool :=
  fun i σ => H i (σ + d i)

theorem shiftH_shiftH (H : Fin n → (Fin s → F) → Bool) (d d' : Word (Fin n) s F) :
    shiftH (shiftH H d) d' = shiftH H (d' + d) := by
  funext i σ
  simp [shiftH, add_assoc]

theorem shiftH_zero (H : Fin n → (Fin s → F) → Bool) : shiftH H 0 = H := by
  funext i σ
  simp [shiftH]

theorem biasN_shiftH (p : ℝ) (H : Fin n → (Fin s → F) → Bool) (d : Word (Fin n) s F) :
    biasN p (shiftH H d) = biasN p H := by
  unfold biasN
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact biasW_comp p (Equiv.addRight (d i)) (H i)

theorem biasExp_shiftH (p : ℝ) (d : Word (Fin n) s F)
    (g : (Fin n → (Fin s → F) → Bool) → ℝ) :
    biasExp p (fun H => g (shiftH H d)) = biasExp p g := by
  unfold biasExp
  let e : (Fin n → (Fin s → F) → Bool) ≃ (Fin n → (Fin s → F) → Bool) :=
    { toFun := fun H => shiftH H d
      invFun := fun H => shiftH H (-d)
      left_inv := fun H => by
        show shiftH (shiftH H d) (-d) = H
        rw [shiftH_shiftH, neg_add_cancel, shiftH_zero]
      right_inv := fun H => by
        show shiftH (shiftH H (-d)) d = H
        rw [shiftH_shiftH, add_neg_cancel, shiftH_zero] }
  exact Fintype.sum_equiv e _ _ (fun H => by
    show biasN p H * g (shiftH H d) = biasN p (shiftH H d) * g (shiftH H d)
    rw [biasN_shiftH])

theorem WHb_shiftH (H : Fin n → (Fin s → F) → Bool) (b : Fin n → Bool) (d y : Word (Fin n) s F) :
    WHb (shiftH H d) b y = WHb H b (y + d) := by
  unfold WHb
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have := Wi_comp (Equiv.addRight (d i)) (H i) (b i) (y i)
  exact this.symm

theorem biasExp_sum {ι : Type} [Fintype ι] (p : ℝ)
    (g : ι → (Fin n → (Fin s → F) → Bool) → ℝ) :
    biasExp p (fun H => ∑ k, g k H) = ∑ k, biasExp p (g k) := by
  unfold biasExp
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem biasExp_const_mul (p c : ℝ) (g : (Fin n → (Fin s → F) → Bool) → ℝ) :
    biasExp p (fun H => c * g H) = c * biasExp p g := by
  unfold biasExp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun H _ => ?_)
  ring

open Classical in
/-- Claim 5.18. -/
theorem claim518 (hs : 1 ≤ s) (C : Submodule F (Word (Fin n) s F))
    (Dec : Word (Fin n) s F → Word (Fin n) s F)
    (S : Set (Fin n → Bool)) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (μ : ℕ → ℝ)
    (hgood : IsGood (C : Set (Word (Fin n) s F)) Dec p μ S) :
    ∀ lam : ℕ, ∀ b ∈ S, ∀ z : Word (Fin n) s F,
      biasExp p (fun H : Fin n → (Fin s → F) → Bool =>
        ‖conv (Bfun (C : Set (Word (Fin n) s F)) Dec) (WHb H b) z‖ ^ 2) ≤ μ lam := by
  intro lam b hb z0
  set B := Bfun (C : Set (Word (Fin n) s F)) Dec with hB
  set E : Word (Fin n) s F → ℝ := fun z =>
    biasExp p (fun H : Fin n → (Fin s → F) → Bool => ‖conv B (WHb H b) z‖ ^ 2) with hEdef
  -- translation invariance
  have hconst : ∀ z, E z = E z0 := by
    intro z
    have h1 : ∀ H : Fin n → (Fin s → F) → Bool,
        conv B (WHb (shiftH H (z0 - z)) b) z = conv B (WHb H b) z0 := by
      intro H
      unfold conv
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [WHb_shiftH]
      congr 2
      abel
    show biasExp p (fun H => ‖conv B (WHb H b) z‖ ^ 2) =
      biasExp p (fun H => ‖conv B (WHb H b) z0‖ ^ 2)
    rw [← biasExp_shiftH p (z0 - z) (fun H => ‖conv B (WHb H b) z‖ ^ 2)]
    simp_rw [h1]
  -- the total
  have htot : ∑ z, E z = (Fintype.card (Word (Fin n) s F) : ℝ) *
      biasExp p (fun H : Fin n → (Fin s → F) → Bool =>
        ∑ e, if e ∈ badSet (C : Set (Word (Fin n) s F)) Dec then
          ‖QAdviceGoodCodes.fourier (WHb H b) e‖ ^ 2 else 0) := by
    rw [hEdef]
    simp only
    rw [← biasExp_sum, ← biasExp_const_mul]
    congr 1
    funext H
    rw [← parseval]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [fourier_conv, hB, fourier_Bfun]
    rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]
    split_ifs <;> simp
  have hle := lemma517 hs C Dec S p hp0 hp1 μ hgood lam b hb
  have hN : (0 : ℝ) < Fintype.card (Word (Fin n) s F) := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ z, E z = (Fintype.card (Word (Fin n) s F) : ℝ) * E z0 := by
    rw [Finset.sum_congr rfl (fun z _ => hconst z), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have : (Fintype.card (Word (Fin n) s F) : ℝ) * E z0 ≤
      (Fintype.card (Word (Fin n) s F) : ℝ) * μ lam := by
    rw [← hsum, htot]
    exact mul_le_mul_of_nonneg_left hle hN.le
  exact le_of_mul_le_mul_left this hN


theorem sum_norm_codeInd (C : Submodule F (Word (Fin n) s F)) :
    ∑ z, ‖codeInd (C : Set (Word (Fin n) s F)) z‖ ^ 2 = 1 := by
  classical
  have hc := ncard_pos_of_zero_mem (C : Set (Word (Fin n) s F)) C.zero_mem
  have h1 : ∀ z, ‖codeInd (C : Set (Word (Fin n) s F)) z‖ ^ 2 =
      if z ∈ (C : Set (Word (Fin n) s F)) then
        ((C : Set (Word (Fin n) s F)).ncard : ℝ)⁻¹ else 0 := by
    intro z
    unfold codeInd
    split_ifs
    · rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    · simp
  simp_rw [h1]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    ← ncard_eq_card_filter]
  have : (0 : ℝ) < (C : Set (Word (Fin n) s F)).ncard := by exact_mod_cast hc
  field_simp

open Classical in
/-- Corollary 5.20. -/
theorem cor520 (hs : 1 ≤ s) (C : Submodule F (Word (Fin n) s F))
    (Dec : Word (Fin n) s F → Word (Fin n) s F)
    (S : Set (Fin n → Bool)) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (μ : ℕ → ℝ)
    (hgood : IsGood (C : Set (Word (Fin n) s F)) Dec p μ S) :
    ∀ lam : ℕ, ∀ b ∈ S,
      biasExp p (fun H : Fin n → (Fin s → F) → Bool =>
        ∑ z, ‖∑ u, ∑ e, if u ∈ dual (C : Set (Word (Fin n) s F)) ∧
            e ∈ badSet (C : Set (Word (Fin n) s F)) Dec ∧ u + e = z
          then QAdviceGoodCodes.fourier (codeInd (C : Set (Word (Fin n) s F))) u *
            QAdviceGoodCodes.fourier (WHb H b) e else 0‖ ^ 2)
        ≤ μ lam := by
  intro lam b hb
  simp_rw [claim519 C Dec]
  simp_rw [norm_mul, mul_pow]
  rw [biasExp_sum]
  simp_rw [biasExp_const_mul]
  calc ∑ z, ‖codeInd (C : Set (Word (Fin n) s F)) z‖ ^ 2 *
        biasExp p (fun H : Fin n → (Fin s → F) → Bool =>
          ‖conv (Bfun (C : Set (Word (Fin n) s F)) Dec) (WHb H b) z‖ ^ 2)
      ≤ ∑ z, ‖codeInd (C : Set (Word (Fin n) s F)) z‖ ^ 2 * μ lam := by
        refine Finset.sum_le_sum (fun z _ => ?_)
        exact mul_le_mul_of_nonneg_left (claim518 hs C Dec S p hp0 hp1 μ hgood lam b hb z)
          (sq_nonneg _)
    _ = μ lam := by rw [← Finset.sum_mul, sum_norm_codeInd, one_mul]


/-! ### ℓ² norms and the measurement bound -/

/-- The ℓ² norm of a function on a finite type, through `EuclideanSpace`. -/
noncomputable def L2 {ι : Type} [Fintype ι] (f : ι → ℂ) : ℝ :=
  ‖(WithLp.toLp 2 f : EuclideanSpace ℂ ι)‖

theorem L2_eq {ι : Type} [Fintype ι] (f : ι → ℂ) : L2 f = Real.sqrt (∑ i, ‖f i‖ ^ 2) := by
  unfold L2
  rw [EuclideanSpace.norm_eq]

theorem L2_sq {ι : Type} [Fintype ι] (f : ι → ℂ) : L2 f ^ 2 = ∑ i, ‖f i‖ ^ 2 := by
  rw [L2_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]

theorem L2_nonneg {ι : Type} [Fintype ι] (f : ι → ℂ) : 0 ≤ L2 f := norm_nonneg _

theorem L2_sub_le {ι : Type} [Fintype ι] (f g : ι → ℂ) : L2 (f - g) ≤ L2 f + L2 g := by
  unfold L2
  rw [WithLp.toLp_sub]
  exact norm_sub_le _ _

theorem L2_sub_comm {ι : Type} [Fintype ι] (f g : ι → ℂ) : L2 (f - g) = L2 (g - f) := by
  unfold L2
  rw [WithLp.toLp_sub, WithLp.toLp_sub, norm_sub_rev]

theorem L2_sub_sub_le {ι : Type} [Fintype ι] (f g h : ι → ℂ) :
    L2 (f - h) ≤ L2 (f - g) + L2 (g - h) := by
  unfold L2
  rw [WithLp.toLp_sub, WithLp.toLp_sub, WithLp.toLp_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem abs_L2_sub_L2_le {ι : Type} [Fintype ι] (f g : ι → ℂ) : |L2 f - L2 g| ≤ L2 (f - g) := by
  unfold L2
  rw [WithLp.toLp_sub]
  exact abs_norm_sub_norm_le _ _

theorem L2_smul {ι : Type} [Fintype ι] (c : ℂ) (f : ι → ℂ) : L2 (c • f) = ‖c‖ * L2 f := by
  unfold L2
  rw [WithLp.toLp_smul, norm_smul]

open Classical in
/-- Measurement probabilities of an event change by at most `2‖a − b‖` between unit vectors. -/
theorem prob_ge {ι : Type} [Fintype ι] (a b : ι → ℂ) (ha : L2 a = 1) (hb : L2 b = 1)
    (A : ι → Prop) :
    (∑ i, if A i then ‖a i‖ ^ 2 else 0) - 2 * L2 (a - b) ≤ ∑ i, if A i then ‖b i‖ ^ 2 else 0 := by
  set pa : ι → ℂ := fun i => if A i then a i else 0
  set pb : ι → ℂ := fun i => if A i then b i else 0
  have hpa : (∑ i, if A i then ‖a i‖ ^ 2 else 0) = L2 pa ^ 2 := by
    rw [L2_sq]; refine Finset.sum_congr rfl (fun i _ => ?_); simp only [pa]; split_ifs <;> simp
  have hpb : (∑ i, if A i then ‖b i‖ ^ 2 else 0) = L2 pb ^ 2 := by
    rw [L2_sq]; refine Finset.sum_congr rfl (fun i _ => ?_); simp only [pb]; split_ifs <;> simp
  have hle : ∀ f : ι → ℂ, L2 (fun i => if A i then f i else 0) ≤ L2 f := by
    intro f
    rw [L2_eq, L2_eq]
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum (fun i _ => ?_)
    split_ifs <;> simp
  have hpa1 : L2 pa ≤ 1 := ha ▸ hle a
  have hpb1 : L2 pb ≤ 1 := hb ▸ hle b
  have hdiff : L2 (pa - pb) ≤ L2 (a - b) := by
    have : pa - pb = fun i => if A i then (a - b) i else 0 := by
      funext i; simp only [pa, pb, Pi.sub_apply]; split_ifs <;> simp
    rw [this]
    exact hle (a - b)
  have h1 := abs_L2_sub_L2_le pa pb
  have h2 : L2 pa ^ 2 - L2 pb ^ 2 ≤ 2 * L2 (a - b) := by
    have hfac : L2 pa ^ 2 - L2 pb ^ 2 = (L2 pa - L2 pb) * (L2 pa + L2 pb) := by ring
    rw [hfac]
    have hs : L2 pa + L2 pb ≤ 2 := by linarith
    have hs0 : 0 ≤ L2 pa + L2 pb := add_nonneg (L2_nonneg _) (L2_nonneg _)
    calc (L2 pa - L2 pb) * (L2 pa + L2 pb) ≤ |L2 pa - L2 pb| * (L2 pa + L2 pb) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hs0
      _ ≤ L2 (a - b) * 2 := mul_le_mul (h1.trans hdiff) hs hs0 (L2_nonneg _)
      _ = 2 * L2 (a - b) := by ring
  rw [hpa, hpb]
  linarith


theorem invFourier_sub (g h : Word (Fin n) s F → ℂ) :
    invFourier (g - h) = invFourier g - invFourier h := by
  funext x
  unfold invFourier
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

theorem invFourier_zero : invFourier (0 : Word (Fin n) s F → ℂ) = 0 := by
  funext x
  unfold invFourier
  simp

theorem invFourier_const_mul (c : ℂ) (g : Word (Fin n) s F → ℂ) :
    invFourier (fun z => c * g z) = fun x => c * invFourier g x := by
  funext x
  unfold invFourier
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  ring

theorem parseval_inv (g : Word (Fin n) s F → ℂ) :
    ∑ x, ‖invFourier g x‖ ^ 2 = ∑ z, ‖g z‖ ^ 2 := by
  have := parseval (invFourier g)
  rw [fourier_invFourier] at this
  exact this.symm

/-- Lemma 5.10's bijection `(w, y) ↦ (u, e) = (y + F(w), w − y − F(w))`. -/
def yzEquiv (Fd : Word (Fin n) s F → Word (Fin n) s F) :
    (Word (Fin n) s F × Word (Fin n) s F) ≃ (Word (Fin n) s F × Word (Fin n) s F) where
  toFun wy := (wy.2 + Fd wy.1, wy.1 - (wy.2 + Fd wy.1))
  invFun ue := (ue.1 + ue.2, ue.1 - Fd (ue.1 + ue.2))
  left_inv wy := by
    obtain ⟨w, y⟩ := wy
    have h : y + Fd w + (w - (y + Fd w)) = w := by abel
    simp only [h, add_sub_cancel_right]
  right_inv ue := by
    obtain ⟨u, e⟩ := ue
    simp only [sub_add_cancel, add_sub_cancel_left]

theorem L2_transfer (A B : Word (Fin n) s F × Word (Fin n) s F → ℂ)
    (h : ∀ v y, A (v, y) = invFourier (fun w => B (w, y)) v) : L2 A = L2 B := by
  rw [L2_eq, L2_eq]
  congr 1
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  simp_rw [h]
  exact parseval_inv _


open Classical in
/-- Lemma 5.10 ([YZ24]) in the form used: the distance between the final state of the
Yamakawa–Zhandry circuit and the target vector is at most `√ε + √δ`, and the final state is a
unit vector. -/
theorem yz_lemma (V W : Word (Fin n) s F → ℂ) (Fd : Word (Fin n) s F → Word (Fin n) s F)
    (GOOD : Set (Word (Fin n) s F × Word (Fin n) s F))
    (hGOOD : ∀ ue ∈ GOOD, Fd (ue.1 + ue.2) = ue.1)
    (hφ : ∑ e, ‖W e‖ ^ 2 = 1) (hψ : ∑ u, ‖V u‖ ^ 2 = 1) :
    L2 (fun vy => yzOut V W Fd vy) = 1 ∧
    L2 ((fun vy => yzOut V W Fd vy) - fun vy => if vy.2 = 0 then tgt V W vy.1 else 0) ≤
      Real.sqrt (errEps V W GOODᶜ) + Real.sqrt (errDelta V W GOODᶜ) := by
  set Vh := QAdviceGoodCodes.fourier V with hVh
  set Wh := QAdviceGoodCodes.fourier W with hWh
  set Ψ : Word (Fin n) s F × Word (Fin n) s F → ℂ :=
    fun wy => Wh (wy.1 - (wy.2 + Fd wy.1)) * Vh (wy.2 + Fd wy.1) with hΨ
  set τ : Word (Fin n) s F × Word (Fin n) s F → ℂ :=
    fun wy => if wy.2 = 0 then conv Vh Wh wy.1 else 0 with hτ
  have hΦ : ∀ v y, yzOut V W Fd (v, y) = invFourier (fun w => Ψ (w, y)) v := fun v y => rfl
  have hT : ∀ v y, (if y = 0 then tgt V W v else 0) = invFourier (fun w => τ (w, y)) v := by
    intro v y
    by_cases hy : y = 0
    · simp only [hy, if_true, hτ]
      have hc : conv Vh Wh = fun z =>
          ((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ) *
            QAdviceGoodCodes.fourier (fun x => V x * W x) z := by
        funext z
        rw [fourier_mul, ← mul_assoc, sqrtN_mul_inv, one_mul]
      rw [show (fun w : Word (Fin n) s F => conv Vh Wh w) = conv Vh Wh from rfl, hc,
        invFourier_const_mul, invFourier_fourier]
      rfl
    · simp only [hy, if_false, hτ]
      rw [show (fun _ : Word (Fin n) s F => (0 : ℂ)) = 0 from rfl, invFourier_zero]
      rfl
  -- unit norm of the final state
  have hnorm : L2 (fun vy => yzOut V W Fd vy) = 1 := by
    rw [L2_transfer _ Ψ hΦ]
    have hsq : L2 Ψ ^ 2 = 1 := by
      rw [L2_sq]
      rw [Fintype.sum_equiv (yzEquiv Fd) (fun wy => ‖Ψ wy‖ ^ 2)
        (fun ue => ‖Vh ue.1‖ ^ 2 * ‖Wh ue.2‖ ^ 2) (fun wy => by
          simp only [hΨ, yzEquiv, Equiv.coe_fn_mk, norm_mul, mul_pow]; ring)]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, hVh, hWh, parseval, parseval, hψ, hφ, one_mul]
    have h0 := L2_nonneg Ψ
    nlinarith [hsq, h0]
  refine ⟨hnorm, ?_⟩
  -- the bad parts
  set gB : Word (Fin n) s F × Word (Fin n) s F → ℂ :=
    fun wy => if (wy.2 + Fd wy.1, wy.1 - (wy.2 + Fd wy.1)) ∈ GOOD then 0 else Ψ wy with hgB
  set τB : Word (Fin n) s F × Word (Fin n) s F → ℂ :=
    fun wy => if wy.2 = 0 then
      ∑ u, ∑ e, (if (u, e) ∈ GOODᶜ ∧ u + e = wy.1 then Vh u * Wh e else 0) else 0 with hτB
  have hτB0 : ∀ w, (∑ u, ∑ e, (if (u, e) ∈ GOODᶜ ∧ u + e = w then Vh u * Wh e else 0)) =
      ∑ u, if (u, w - u) ∈ GOOD then 0 else Vh u * Wh (w - u) := by
    intro w
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_eq_single (w - u)]
    · by_cases hg : (u, w - u) ∈ GOOD
      · rw [if_neg (fun h => h.1 hg), if_pos hg]
      · rw [if_pos ⟨hg, by abel⟩, if_neg hg]
    · intro e _ he
      rw [if_neg]
      rintro ⟨_, h2⟩
      exact he (by rw [← h2]; abel)
    · simp
  have hdecomp : Ψ - τ = gB - τB := by
    funext wy
    obtain ⟨w, y⟩ := wy
    simp only [Pi.sub_apply, hgB, hτB, hτ]
    by_cases hg : (y + Fd w, w - (y + Fd w)) ∈ GOOD
    · have hFw : Fd w = y + Fd w := by
        have := hGOOD _ hg
        simp only at this
        rwa [show y + Fd w + (w - (y + Fd w)) = w by abel] at this
      have hy : y = 0 := by
        have h2 : y + Fd w = 0 + Fd w := by rw [← hFw, zero_add]
        exact add_right_cancel h2
      subst hy
      simp only [if_true, if_pos hg, zero_sub]
      rw [hτB0]
      unfold conv
      have this : ∀ u, Vh u * Wh (w - u) - (if (u, w - u) ∈ GOOD then 0 else Vh u * Wh (w - u)) =
          if u = Fd w then Vh u * Wh (w - u) else 0 := by
        intro u
        by_cases hu : (u, w - u) ∈ GOOD
        · have hu' : u = Fd w := by
            have := hGOOD _ hu
            simp only at this
            rw [show u + (w - u) = w by abel] at this
            exact this.symm
          rw [if_pos hu, if_pos hu', sub_zero]
        · rw [if_neg hu, sub_self]
          by_cases hu' : u = Fd w
          · subst hu'
            simp only [zero_add] at hg
            exact absurd hg hu
          · rw [if_neg hu']
      have hsum : ∑ y, Vh y * Wh (w - y) -
          ∑ u, (if (u, w - u) ∈ GOOD then 0 else Vh u * Wh (w - u)) = Ψ (w, 0) := by
        rw [← Finset.sum_sub_distrib]
        simp_rw [this]
        rw [Finset.sum_ite_eq' Finset.univ (Fd w)]
        simp only [Finset.mem_univ, if_true, zero_add, Ψ]
        ring
      linear_combination (-1 : ℂ) * hsum
    · rw [if_neg hg]
      by_cases hy : y = 0
      · subst hy
        simp only [if_true]
        rw [hτB0]
        unfold conv
        congr 1
        refine Finset.sum_congr rfl (fun u _ => ?_)
        by_cases hu : (u, w - u) ∈ GOOD
        · exfalso
          have hu' : u = Fd w := by
            have := hGOOD _ hu
            simp only at this
            rw [show u + (w - u) = w by abel] at this
            exact this.symm
          subst hu'
          simp only [zero_add] at hg
          exact hg hu
        · rw [if_neg hu]
      · simp only [if_neg hy]
  have hgB_sq : L2 gB ^ 2 = errEps V W GOODᶜ := by
    rw [L2_sq]
    unfold errEps
    rw [Fintype.sum_equiv (yzEquiv Fd) (fun wy => ‖gB wy‖ ^ 2)
      (fun ue => if ue ∈ GOODᶜ then ‖Vh ue.1 * Wh ue.2‖ ^ 2 else 0) (fun wy => by
        simp only [hgB, yzEquiv, Equiv.coe_fn_mk, Set.mem_compl_iff]
        split_ifs <;> simp [hΨ, mul_comm])]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun e _ => ?_))
    by_cases h : (u, e) ∈ GOODᶜ
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  have hτB_sq : L2 τB ^ 2 = errDelta V W GOODᶜ := by
    rw [L2_sq]
    unfold errDelta
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Finset.sum_eq_single (0 : Word (Fin n) s F)]
    · simp only [hτB, if_true]
      congr 2
      refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun e _ => ?_))
      by_cases h : (u, e) ∈ GOODᶜ ∧ u + e = w
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]
    · intro y _ hy
      simp [hτB, hy]
    · simp
  have hgB_le : L2 gB = Real.sqrt (errEps V W GOODᶜ) := by
    rw [← hgB_sq, Real.sqrt_sq (L2_nonneg _)]
  have hτB_le : L2 τB = Real.sqrt (errDelta V W GOODᶜ) := by
    rw [← hτB_sq, Real.sqrt_sq (L2_nonneg _)]
  have htr : L2 ((fun vy => yzOut V W Fd vy) - fun vy => if vy.2 = 0 then tgt V W vy.1 else 0) =
      L2 (Ψ - τ) := by
    apply L2_transfer
    intro v y
    simp only [Pi.sub_apply]
    rw [hΦ, hT, ← Pi.sub_apply, ← invFourier_sub]
    rfl
  rw [htr, hdecomp, ← hgB_le, ← hτB_le]
  exact L2_sub_le _ _


open Classical in
/-- Corollary 5.11. -/
theorem cor511 (V W : Word (Fin n) s F → ℂ) (Fd : Word (Fin n) s F → Word (Fin n) s F)
    (GOOD : Set (Word (Fin n) s F × Word (Fin n) s F))
    (hGOOD : ∀ ue ∈ GOOD, Fd (ue.1 + ue.2) = ue.1) (ε δ : ℝ)
    (hε : errEps V W GOODᶜ ≤ ε) (hδ : errDelta V W GOODᶜ ≤ δ)
    (hφ : ∑ e, ‖W e‖ ^ 2 = 1) (hψ : ∑ u, ‖V u‖ ^ 2 = 1) (P : Word (Fin n) s F → Prop)
    (htgt : tgtNormSq V W ≠ 0) :
    tgtProb V W P - 8 * (Real.sqrt ε + Real.sqrt δ) ≤ yzProb V W Fd P := by
  obtain ⟨hΦ1, hdist⟩ := yz_lemma V W Fd GOOD hGOOD hφ hψ
  set Φ : Word (Fin n) s F × Word (Fin n) s F → ℂ := fun vy => yzOut V W Fd vy with hΦdef
  set T : Word (Fin n) s F × Word (Fin n) s F → ℂ :=
    fun vy => if vy.2 = 0 then tgt V W vy.1 else 0 with hTdef
  have hη : L2 (Φ - T) ≤ Real.sqrt ε + Real.sqrt δ :=
    hdist.trans (add_le_add (Real.sqrt_le_sqrt hε) (Real.sqrt_le_sqrt hδ))
  have hTsq : L2 T ^ 2 = tgtNormSq V W := by
    rw [L2_sq, Fintype.sum_prod_type]
    unfold tgtNormSq
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.sum_eq_single (0 : Word (Fin n) s F)]
    · simp [hTdef]
    · intro y _ hy; simp [hTdef, hy]
    · simp
  have ht0 : L2 T ≠ 0 := by
    intro h
    apply htgt
    rw [← hTsq, h]
    ring
  have htpos : 0 < L2 T := lt_of_le_of_ne (L2_nonneg _) (Ne.symm ht0)
  set t := L2 T with htdef
  set T' : Word (Fin n) s F × Word (Fin n) s F → ℂ := ((t : ℂ)⁻¹) • T with hT'def
  have hT'1 : L2 T' = 1 := by
    rw [hT'def, L2_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos,
      inv_mul_cancel₀ ht0]
  have hT'T : L2 (T' - T) = |1 - t| := by
    have : T' - T = ((t : ℂ)⁻¹ - 1) • T := by
      rw [hT'def, sub_smul, one_smul]
    rw [this, L2_smul]
    have h1 : ((t : ℂ)⁻¹ - 1) = (((t⁻¹ - 1 : ℝ)) : ℂ) := by push_cast; rfl
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
    show |t⁻¹ - 1| * t = |1 - t|
    have h2 : (t⁻¹ - 1) * t = 1 - t := by field_simp
    rw [← h2, abs_mul, abs_of_pos htpos]
  have h1t : |1 - t| ≤ L2 (Φ - T) := by
    rw [← hΦ1]
    exact abs_L2_sub_L2_le Φ T
  have hdist' : L2 (T' - Φ) ≤ 2 * L2 (Φ - T) := by
    calc L2 (T' - Φ) ≤ L2 (T' - T) + L2 (T - Φ) := L2_sub_sub_le T' T Φ
      _ = |1 - t| + L2 (Φ - T) := by rw [hT'T, L2_sub_comm T Φ]
      _ ≤ 2 * L2 (Φ - T) := by linarith
  have hprob := prob_ge T' Φ hT'1 hΦ1 (fun vy => P vy.1)
  have hlhs : (∑ vy : Word (Fin n) s F × Word (Fin n) s F,
      if P vy.1 then ‖T' vy‖ ^ 2 else 0) = tgtProb V W P := by
    unfold tgtProb
    rw [← hTsq, Fintype.sum_prod_type]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.sum_eq_single (0 : Word (Fin n) s F)]
    · simp only [hT'def, hTdef, Pi.smul_apply, smul_eq_mul, if_true]
      split_ifs
      · rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos htpos]
        field_simp
      · simp
    · intro y _ hy; simp [hT'def, hTdef, hy]
    · simp
  have hrhs : (∑ vy : Word (Fin n) s F × Word (Fin n) s F,
      if P vy.1 then ‖Φ vy‖ ^ 2 else 0) = yzProb V W Fd P := by
    unfold yzProb
    rw [Fintype.sum_prod_type]
  rw [hlhs, hrhs] at hprob
  have hsq0 : 0 ≤ Real.sqrt ε + Real.sqrt δ := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  linarith

end QAK

open QAK in
theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F] {n s : ℕ}
    (V W : Word (Fin n) s F → ℂ) (Fd : Word (Fin n) s F → Word (Fin n) s F)
    (GOOD : Set (Word (Fin n) s F × Word (Fin n) s F))
    (hGOOD : ∀ ue ∈ GOOD, Fd (ue.1 + ue.2) = ue.1) (ε δ : ℝ)
    (hε : errEps V W GOODᶜ ≤ ε) (hδ : errDelta V W GOODᶜ ≤ δ)
    (hφ : ∑ e, ‖W e‖ ^ 2 = 1) (hψ : ∑ u, ‖V u‖ ^ 2 = 1) (P : Word (Fin n) s F → Prop)
    (htgt : tgtNormSq V W ≠ 0) :
    tgtProb V W P - 8 * (Real.sqrt ε + Real.sqrt δ) ≤ yzProb V W Fd P :=
  cor511 V W Fd GOOD hGOOD ε δ hε hδ hφ hψ P htgt
