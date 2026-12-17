-- Prove2me | solution 1 for QAdviceGoodCodes.claim_5_14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:36:04.128613+00:00
-- url     : https://prove2.me/submissions/6bb5f7bd-3d88-40b4-80a7-f67b5fc2839c

import Mathlib
import Definitions.hex_6c.hex_5f.Def_QAdviceGoodCodes_Fourier

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open QAdviceGoodCodes Matrix

namespace QAFT2

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem ringChar_neZero : NeZero (ringChar F) := ⟨CharP.char_ne_zero_of_finite F (ringChar F)⟩

theorem chr_eq_std (x : F) :
    chr x = (@ZMod.stdAddChar (ringChar F) ringChar_neZero) (ftr x) := by
  haveI := (ringChar_neZero : NeZero (ringChar F))
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rfl

theorem ftr_zero : ftr (0 : F) = 0 := by
  unfold ftr
  simp only [map_zero]

theorem chr_zero : chr (0 : F) = 1 := by
  haveI := (ringChar_neZero : NeZero (ringChar F))
  rw [chr_eq_std, ftr_zero, AddChar.map_zero_eq_one]

variable {s : ℕ}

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

end QAFT2

open QAFT2 in
theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F] {s : ℕ} (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    biasExp1 p (fun Hi : (Fin s → F) → Bool => ‖fourierSym (Wi Hi (b i)) 0‖ ^ 2) =
        (if b i then p else 1 - p) ∧
      ∀ σ σ' : Fin s → F, σ ≠ 0 → σ' ≠ 0 →
        biasExp1 p (fun Hi : (Fin s → F) → Bool => ‖fourierSym (Wi Hi (b i)) σ‖ ^ 2) =
          biasExp1 p (fun Hi : (Fin s → F) → Bool => ‖fourierSym (Wi Hi (b i)) σ'‖ ^ 2) := by
  constructor
  · simp_rw [norm_fourierSym_zero]
    unfold biasExp1
    have hN : (0 : ℝ) < Fintype.card (Fin s → F) := by exact_mod_cast Fintype.card_pos
    have h1 : ∀ G : (Fin s → F) → Bool, biasW p G *
        (((preimg G (b i)).card : ℝ) / (Fintype.card (Fin s → F) : ℝ)) =
        (Fintype.card (Fin s → F) : ℝ)⁻¹ *
          ∑ e, biasW p G * (if G e = b i then 1 else 0) := by
      intro G
      rw [← Finset.mul_sum, Finset.sum_boole]
      unfold preimg
      field_simp
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [biasExp1_indicator]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  · intro σ σ' hσ hσ'
    obtain ⟨π, hπ⟩ := exists_perm_sdot σ σ' hσ hσ'
    have h1 : ∀ H : (Fin s → F) → Bool,
        ‖fourierSym (Wi H (b i)) σ‖ ^ 2 = ‖fourierSym (Wi (H ∘ π) (b i)) σ'‖ ^ 2 := by
      intro H
      rw [fourierSym_perm σ σ' π hπ]
      congr 3
      funext e
      exact Wi_comp π H (b i) e
    simp_rw [h1]
    exact biasExp1_comp p π (fun H => ‖fourierSym (Wi H (b i)) σ'‖ ^ 2)
