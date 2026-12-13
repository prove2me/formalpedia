-- Prove2me | solution 1 for DupuisDecoupling.Decoupling.lemma_I_3
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T13:41:38.737754+00:00
-- url     : https://prove2.me/submissions/25561348-a7c2-42bc-aacb-f2b6989b2366

import Mathlib
import Definitions.hex_3f.hex_33.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal
set_option autoImplicit false
theorem bn_spec {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ (U : Matrix n n ℂ) (d : n → ℝ), U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ (∀ i, 0 ≤ d i) ∧
      A = U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ := by
  refine ⟨hA.1.eigenvectorUnitary, hA.1.eigenvalues, ?_, ?_, hA.eigenvalues_nonneg, ?_⟩
  · exact Matrix.mem_unitaryGroup_iff.1 (hA.1.eigenvectorUnitary).2
  · exact Matrix.mem_unitaryGroup_iff'.1 (hA.1.eigenvectorUnitary).2
  · have h := hA.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h

theorem bn_conj_mul {n : Type} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ} (h : Uᴴ * U = 1)
    (a b : n → ℂ) : (U * Matrix.diagonal a * Uᴴ) * (U * Matrix.diagonal b * Uᴴ) =
      U * Matrix.diagonal (fun i => a i * b i) * Uᴴ := by
  calc (U * Matrix.diagonal a * Uᴴ) * (U * Matrix.diagonal b * Uᴴ)
      = U * Matrix.diagonal a * (Uᴴ * U) * Matrix.diagonal b * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]

theorem bn_pinv {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ K : Matrix n n ℂ, Kᴴ = K ∧ K * A = A * K ∧ A * K * A = A ∧ K * A * K = K := by
  obtain ⟨U, d, h1, h2, hd, h⟩ := bn_spec hA
  refine ⟨U * Matrix.diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ)) * Uᴴ, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 3
    ext i
    simp
  · rw [h, bn_conj_mul h2, bn_conj_mul h2]
    simp only [mul_comm]
  · rw [h, bn_conj_mul h2, bn_conj_mul h2]
    congr 3
    ext i
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_inv_mul_cancel]
  · rw [h, bn_conj_mul h2, bn_conj_mul h2]
    congr 3
    ext i
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    by_cases h0 : d i = 0
    · simp [h0]
    · rw [inv_mul_cancel₀ h0, one_mul]

theorem bn_supp {n : Type} [Fintype n] [DecidableEq n] {ρ S N : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hle : ρ ≤ S) (hN : S * N = 0) : ρ * N = 0 := by
  have h0 : (Nᴴ * (S - ρ) * N).PosSemidef := (Matrix.le_iff.1 hle).conjTranspose_mul_mul_same N
  have e : Nᴴ * (S - ρ) * N = -(Nᴴ * ρ * N) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Nᴴ S, hN]; simp
  rw [e] at h0
  have h1 : (0 : Matrix n n ℂ) ≤ Nᴴ * ρ * N :=
    Matrix.nonneg_iff_posSemidef.2 (hρ.conjTranspose_mul_mul_same N)
  have h2 : Nᴴ * ρ * N ≤ 0 := neg_nonneg.1 (Matrix.nonneg_iff_posSemidef.2 h0)
  have h3 : Nᴴ * ρ * N = 0 := le_antisymm h2 h1
  have hs : CFC.sqrt ρ * CFC.sqrt ρ = ρ :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.2 hρ)
  have hh : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg ρ)).1
  have h4 : (CFC.sqrt ρ * N)ᴴ * (CFC.sqrt ρ * N) = 0 := by
    rw [Matrix.conjTranspose_mul, hh, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt ρ), hs,
      ← Matrix.mul_assoc, h3]
  have h5 := Matrix.conjTranspose_mul_self_eq_zero.1 h4
  rw [← hs, Matrix.mul_assoc, h5, Matrix.mul_zero]

theorem bn_le_one {n : Type} [Fintype n] [DecidableEq n] {Q : Matrix n n ℂ}
    (hQ : Q.PosSemidef) (h : Q * Q ≤ 1) : Q ≤ 1 := by
  obtain ⟨U, d, h1, h2, hd, e⟩ := bn_spec hQ
  have key : ∀ a : n → ℂ, (1 : Matrix n n ℂ) - U * Matrix.diagonal a * Uᴴ =
      U * Matrix.diagonal (fun i => 1 - a i) * Uᴴ := by
    intro a
    have : (Matrix.diagonal fun i => 1 - a i) = 1 - Matrix.diagonal a := by
      rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1]
  have h3 := (Matrix.le_iff.1 h).conjTranspose_mul_mul_same U
  rw [e, bn_conj_mul h2, key] at h3
  have e4 : ∀ D : Matrix n n ℂ, Uᴴ * (U * D * Uᴴ) * U = D := by
    intro D
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.mul_assoc, h2,
      Matrix.mul_one]
  rw [e4, Matrix.posSemidef_diagonal_iff] at h3
  rw [Matrix.le_iff, e, key]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same (Matrix.posSemidef_diagonal_iff.2 ?_) U
  intro i
  have h5 := h3 i
  rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.zero_le_real] at h5
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.zero_le_real]
  nlinarith [hd i]

theorem bn_ptrace {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ψ : A × B → ℂ) (P : Matrix B B ℂ) :
    QFairEx.ptraceRight (((1 : Matrix A A ℂ) ⊗ₖ P) * DupuisDecoupling.Decoupling.proj ψ *
        ((1 : Matrix A A ℂ) ⊗ₖ P)ᴴ) =
      (Matrix.of fun a b => ψ (a, b)) * (Pᵀ * Pᵀᴴ) * (Matrix.of fun a b => ψ (a, b))ᴴ := by
  have e : ((1 : Matrix A A ℂ) ⊗ₖ P) * DupuisDecoupling.Decoupling.proj ψ *
      ((1 : Matrix A A ℂ) ⊗ₖ P)ᴴ = DupuisDecoupling.Decoupling.proj
        (((1 : Matrix A A ℂ) ⊗ₖ P) *ᵥ ψ) := by
    unfold DupuisDecoupling.Decoupling.proj
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]
  have e2 : ∀ a b, (((1 : Matrix A A ℂ) ⊗ₖ P) *ᵥ ψ) (a, b) =
      ((Matrix.of fun a b => ψ (a, b)) * Pᵀ) a b := by
    intro a b
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · exact Finset.sum_congr rfl fun x _ => by simp [mul_comm]
    · intro x _ hx; simp [Ne.symm hx]
    · simp
  rw [e]
  have e3 : (Matrix.of fun a b => ψ (a, b)) * (Pᵀ * Pᵀᴴ) * (Matrix.of fun a b => ψ (a, b))ᴴ =
      ((Matrix.of fun a b => ψ (a, b)) * Pᵀ) * ((Matrix.of fun a b => ψ (a, b)) * Pᵀ)ᴴ := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [e3]
  ext i j
  rw [Matrix.mul_apply]
  unfold QFairEx.ptraceRight DupuisDecoupling.Decoupling.proj
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.vecMulVec_apply, Pi.star_apply, e2, e2, Matrix.conjTranspose_apply]

open DupuisDecoupling.Decoupling in
theorem solution {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ψ : A × B → ℂ) (ρ : Matrix A A ℂ) (hρ : ρ.PosSemidef)
    (hle : ρ ≤ QFairEx.ptraceRight (proj ψ)) :
    ∃ P : Matrix B B ℂ, P.PosSemidef ∧ P ≤ 1 ∧
      QFairEx.ptraceRight (((1 : Matrix A A ℂ) ⊗ₖ P) * proj ψ * ((1 : Matrix A A ℂ) ⊗ₖ P)ᴴ) = ρ := by
  set Ψ : Matrix A B ℂ := Matrix.of fun a b => ψ (a, b) with hΨ
  have hS : QFairEx.ptraceRight (proj ψ) = Ψ * Ψᴴ := by
    have := bn_ptrace ψ (1 : Matrix B B ℂ)
    simpa using this
  rw [hS] at hle
  have hSp : (Ψ * Ψᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Ψ
  obtain ⟨K, k1, k2, k3, k4⟩ := bn_pinv hSp
  have hN : ρ * (1 - K * (Ψ * Ψᴴ)) = 0 := bn_supp hρ hle (by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, k3, sub_self])
  have hr : ρ * (K * (Ψ * Ψᴴ)) = ρ := by
    rw [Matrix.mul_sub, Matrix.mul_one] at hN
    exact (sub_eq_zero.1 hN).symm
  have hl : (Ψ * Ψᴴ) * K * ρ = ρ := by
    have := congrArg Matrix.conjTranspose hr
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, k1, hρ.1.eq, hSp.1.eq] at this
  set W : Matrix A B ℂ := K * Ψ with hW
  set R : Matrix B B ℂ := Wᴴ * ρ * W with hR
  have hRp : R.PosSemidef := hρ.conjTranspose_mul_mul_same W
  have hWW : Wᴴ * (Ψ * Ψᴴ) * W = Ψᴴ * K * Ψ := by
    rw [hW, Matrix.conjTranspose_mul, k1]
    calc Ψᴴ * K * (Ψ * Ψᴴ) * (K * Ψ) = Ψᴴ * (K * (Ψ * Ψᴴ) * K) * Ψ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [k4]
  have hE : (1 - Ψᴴ * K * Ψ).PosSemidef := by
    have hh : (Ψᴴ * K * Ψ)ᴴ = Ψᴴ * K * Ψ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, k1,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hi : (Ψᴴ * K * Ψ) * (Ψᴴ * K * Ψ) = Ψᴴ * K * Ψ := by
      calc (Ψᴴ * K * Ψ) * (Ψᴴ * K * Ψ) = Ψᴴ * (K * (Ψ * Ψᴴ) * K) * Ψ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [k4]
    have : 1 - Ψᴴ * K * Ψ = (1 - Ψᴴ * K * Ψ)ᴴ * (1 - Ψᴴ * K * Ψ) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hh, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.sub_mul, hi]
      simp
    rw [this]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hR1 : R ≤ 1 := by
    have a1 : R ≤ Ψᴴ * K * Ψ := by
      rw [← hWW, Matrix.le_iff, hR, ← Matrix.sub_mul, ← Matrix.mul_sub]
      exact (Matrix.le_iff.1 hle).conjTranspose_mul_mul_same W
    exact a1.trans (Matrix.le_iff.2 hE)
  have hQ : (CFC.sqrt R).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)
  have hQ1 : CFC.sqrt R ≤ 1 := by
    exact bn_le_one hQ (by
      rw [CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.2 hRp)]; exact hR1)
  have hQQ : CFC.sqrt R * CFC.sqrt R = R :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.2 hRp)
  refine ⟨(CFC.sqrt R)ᵀ, hQ.transpose, ?_, ?_⟩
  · have := (Matrix.le_iff.1 hQ1).transpose
    rw [Matrix.transpose_sub, Matrix.transpose_one] at this
    exact Matrix.le_iff.2 this
  · rw [bn_ptrace, Matrix.transpose_transpose, hQ.1.eq, hQQ, ← hΨ, hR, hW,
      Matrix.conjTranspose_mul, k1]
    calc Ψ * (Ψᴴ * K * ρ * (K * Ψ)) * Ψᴴ = (Ψ * Ψᴴ) * K * ρ * (K * (Ψ * Ψᴴ)) := by
          simp only [Matrix.mul_assoc]
      _ = ρ := by rw [hl, hr]
