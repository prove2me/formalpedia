-- Prove2me | solution 1 for QuadMatIneq.Finsler.theta_psd_ker_schur
-- status  : ACCEPTED   (prove)
-- author  : @vebis
-- created : 2026-10-21T02:29:06.365462+00:00
-- url     : https://prove2.me/submissions/879b93f6-33be-48bf-b797-11a98e3035c7

import Mathlib
import Definitions.hex_a7.hex_80.Def_QuadMatIneq_Finsler_QMI

set_option autoImplicit false
open Matrix QuadMatIneq.Basic QuadMatIneq.Finsler

section QMFPrelude
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem qmf_mp_unique (A : Matrix m n ℝ) (X Y : Matrix n m ℝ)
    (hX : IsMoorePenrose A X) (hY : IsMoorePenrose A Y) : X = Y := by
  obtain ⟨hX1, hX2, hX3, hX4⟩ := hX
  obtain ⟨hY1, hY2, hY3, hY4⟩ := hY
  have h1 : A * X = A * Y := by
    calc A * X = (A * Y * A) * X := by rw [hY1]
      _ = (A * Y) * (A * X) := by simp only [Matrix.mul_assoc]
      _ = (A * Y)ᵀ * (A * X)ᵀ := by rw [hY3, hX3]
      _ = (A * X * A * Y)ᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (A * Y)ᵀ := by rw [hX1]
      _ = A * Y := hY3
  have h2 : X * A = Y * A := by
    calc X * A = X * (A * Y * A) := by rw [hY1]
      _ = (X * A) * (Y * A) := by simp only [Matrix.mul_assoc]
      _ = (X * A)ᵀ * (Y * A)ᵀ := by rw [hY4, hX4]
      _ = (Y * A * X * A)ᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Y * A)ᵀ := by
          have : Y * A * (X * A) = Y * A := by
            calc Y * A * (X * A) = Y * (A * X * A) := by simp only [Matrix.mul_assoc]
              _ = Y * A := by rw [hX1]
          simp only [Matrix.mul_assoc] at this ⊢
          rw [this]
      _ = Y * A := hY4
  calc X = X * A * X := hX2.symm
    _ = Y * A * X := by rw [h2]
    _ = Y * (A * X) := by rw [Matrix.mul_assoc]
    _ = Y * (A * Y) := by rw [h1]
    _ = Y * A * Y := by rw [Matrix.mul_assoc]
    _ = Y := hY2

theorem qmf_conj_transpose (U X : Matrix n n ℝ) : (U * X * Uᵀ)ᵀ = U * Xᵀ * Uᵀ := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

theorem qmf_mp_conj (U D E : Matrix n n ℝ) (h1 : U * Uᵀ = 1) (h2 : Uᵀ * U = 1)
    (hD : IsMoorePenrose D E) : IsMoorePenrose (U * D * Uᵀ) (U * E * Uᵀ) := by
  obtain ⟨p1, p2, p3, p4⟩ := hD
  have h2' : ∀ Y : Matrix n n ℝ, Uᵀ * (U * Y) = Y := by
    intro Y; rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have e1 : U * D * Uᵀ * (U * E * Uᵀ) = U * (D * E) * Uᵀ := by
    simp only [Matrix.mul_assoc, h2']
  have e2 : U * E * Uᵀ * (U * D * Uᵀ) = U * (E * D) * Uᵀ := by
    simp only [Matrix.mul_assoc, h2']
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc U * D * Uᵀ * (U * E * Uᵀ) * (U * D * Uᵀ) = U * (D * E * D) * Uᵀ := by
          simp only [Matrix.mul_assoc, h2']
      _ = U * D * Uᵀ := by rw [p1]
  · calc U * E * Uᵀ * (U * D * Uᵀ) * (U * E * Uᵀ) = U * (E * D * E) * Uᵀ := by
          simp only [Matrix.mul_assoc, h2']
      _ = U * E * Uᵀ := by rw [p2]
  · rw [e1, qmf_conj_transpose, p3]
  · rw [e2, qmf_conj_transpose, p4]

theorem qmf_mp_diag (l : n → ℝ) :
    IsMoorePenrose (diagonal l) (diagonal (fun i => (l i)⁻¹)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; by_cases h : l i = 0 <;> simp [h]
  · rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; by_cases h : l i = 0 <;> simp [h]
  · rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_transpose]
  · rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_transpose]

theorem qmf_mp_exists_symm (A : Matrix n n ℝ) (hA : Aᵀ = A) : ∃ X, IsMoorePenrose A X := by
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA
  set U : Matrix n n ℝ := (hH.eigenvectorUnitary : Matrix n n ℝ) with hU
  set l : n → ℝ := hH.eigenvalues with hl
  have hUU : U * Uᵀ = 1 := by
    have := (Unitary.mem_iff.mp hH.eigenvectorUnitary.2).2
    simpa [hU, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hUU' : Uᵀ * U = 1 := by
    have := (Unitary.mem_iff.mp hH.eigenvectorUnitary.2).1
    simpa [hU, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hAeq : A = U * diagonal l * Uᵀ := by
    have := hH.spectral_theorem
    rw [this]
    simp [hU, hl, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨U * diagonal (fun i => (l i)⁻¹) * Uᵀ, ?_⟩
  rw [hAeq]
  exact qmf_mp_conj U _ _ hUU hUU' (qmf_mp_diag l)

theorem qmf_pinv_spec (A : Matrix n n ℝ) (hA : Aᵀ = A) : IsMoorePenrose A (pinv A) :=
  Classical.epsilon_spec (qmf_mp_exists_symm A hA)

theorem qmf_pinv_symm (A : Matrix n n ℝ) (hA : Aᵀ = A) : (pinv A)ᵀ = pinv A := by
  have h := qmf_pinv_spec A hA
  obtain ⟨p1, p2, p3, p4⟩ := h
  apply qmf_mp_unique A
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have := congrArg Matrix.transpose p1
      simpa [Matrix.transpose_mul, hA, Matrix.mul_assoc] using this
    · have := congrArg Matrix.transpose p2
      simpa [Matrix.transpose_mul, hA, Matrix.mul_assoc] using this
    · have := congrArg Matrix.transpose p4
      simp only [Matrix.transpose_mul, hA, Matrix.transpose_transpose] at this
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hA]
      exact this
    · have := congrArg Matrix.transpose p3
      simp only [Matrix.transpose_mul, hA, Matrix.transpose_transpose] at this
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hA]
      exact this
  · exact qmf_pinv_spec A hA

end QMFPrelude
section QMFPrelude2
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem qmf_qmiForm (P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (Z : Matrix κ ι ℝ) :
    qmiForm P Z = P.toBlocks₁₁ + P.toBlocks₁₂ * Z + Zᵀ * P.toBlocks₂₁ + Zᵀ * P.toBlocks₂₂ * Z := by
  unfold qmiForm
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks P]
  rw [Matrix.transpose_fromRows, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
  simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

theorem qmf_cong (P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (Z : Matrix κ ι ℝ) :
    (Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 Z 1)ᵀ * P * Matrix.fromBlocks 1 0 Z 1 =
      Matrix.fromBlocks (qmiForm P Z) (P.toBlocks₁₂ + Zᵀ * P.toBlocks₂₂)
        (P.toBlocks₂₁ + P.toBlocks₂₂ * Z) P.toBlocks₂₂ := by
  rw [qmf_qmiForm]
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks P]
  simp only [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply]
  congr 1 <;> simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] <;> abel

end QMFPrelude2
section QMFPrelude3
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem qmf_mat_zero {p q : Type*} [Fintype q] [DecidableEq q] (M : Matrix p q ℝ)
    (h : ∀ v : q → ℝ, M *ᵥ v = 0) : M = 0 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa using this

theorem qmf_ker_mul {p : Type*} (A : Matrix κ κ ℝ) (hA : Aᵀ = A) (B : Matrix p κ ℝ)
    (hker : ∀ v : κ → ℝ, A *ᵥ v = 0 → B *ᵥ v = 0) : B * (pinv A * A) = B := by
  have hspec := qmf_pinv_spec A hA
  have hAC : A * (1 - pinv A * A) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hspec.1, sub_self]
  have h0 : B * (1 - pinv A * A) = 0 := by
    apply qmf_mat_zero
    intro v
    rw [← Matrix.mulVec_mulVec]
    apply hker
    rw [Matrix.mulVec_mulVec, hAC, Matrix.zero_mulVec]
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h0
  exact h0.symm

theorem qmf_blocks_symm (P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (hP : Pᵀ = P) :
    P.toBlocks₁₁ᵀ = P.toBlocks₁₁ ∧ P.toBlocks₁₂ᵀ = P.toBlocks₂₁ ∧ P.toBlocks₂₁ᵀ = P.toBlocks₁₂ ∧
      P.toBlocks₂₂ᵀ = P.toBlocks₂₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    have := congrFun (congrFun hP (Sum.inl i)) (Sum.inl j)
    simpa [Matrix.toBlocks₁₁] using this
  · ext i j
    have := congrFun (congrFun hP (Sum.inr i)) (Sum.inl j)
    simpa [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁] using this
  · ext i j
    have := congrFun (congrFun hP (Sum.inl i)) (Sum.inr j)
    simpa [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁] using this
  · ext i j
    have := congrFun (congrFun hP (Sum.inr i)) (Sum.inr j)
    simpa [Matrix.toBlocks₂₂] using this

theorem qmf_herm_T (P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (h : P.IsHermitian) : Pᵀ = P := by
  have := h.eq
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

end QMFPrelude3
section QMFPrelude4
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem qmf_ker_left {p q : Type*} (A : Matrix κ κ ℝ) (hA : Aᵀ = A) (B : Matrix p κ ℝ)
    (hker : ∀ v : κ → ℝ, A *ᵥ v = 0 → B *ᵥ v = 0) :
    (∀ W : Matrix κ q ℝ, B * (pinv A * (A * W)) = B * W) ∧ A * (pinv A * Bᵀ) = Bᵀ := by
  have hk := qmf_ker_mul A hA B hker
  have hspec := qmf_pinv_spec A hA
  have hXs := qmf_pinv_symm A hA
  have hXN : (pinv A * A)ᵀ = pinv A * A := hspec.2.2.2
  refine ⟨fun W => ?_, ?_⟩
  · rw [← Matrix.mul_assoc (pinv A), ← Matrix.mul_assoc, hk]
  · have hcomm : A * pinv A = pinv A * A := by
      have := hXN
      rw [Matrix.transpose_mul, hXs, hA] at this
      exact this
    have := congrArg Matrix.transpose hk
    rw [Matrix.transpose_mul, hXN] at this
    rw [← Matrix.mul_assoc, hcomm]
    exact this

theorem qmf_pinv_idem (A : Matrix κ κ ℝ) (hA : Aᵀ = A) {q : Type*} (W : Matrix κ q ℝ) :
    pinv A * (A * (pinv A * W)) = pinv A * W := by
  have := (qmf_pinv_spec A hA).2.1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, this]

end QMFPrelude4
theorem qmf_eq_4_7 {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M N : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (hMh : M.IsHermitian) (hNh : N.IsHermitian)
    (hMker : ∀ v : κ → ℝ, M.toBlocks₂₂ *ᵥ v = 0 → M.toBlocks₁₂ *ᵥ v = 0) :
    Theta M N = schur M +
      (pinv M.toBlocks₂₂ * M.toBlocks₂₁ - pinv N.toBlocks₂₂ * N.toBlocks₂₁)ᵀ * M.toBlocks₂₂ *
        (pinv M.toBlocks₂₂ * M.toBlocks₂₁ - pinv N.toBlocks₂₂ * N.toBlocks₂₁) ∧
    M.toBlocks₂₂ * (pinv M.toBlocks₂₂ * M.toBlocks₂₁ - pinv N.toBlocks₂₂ * N.toBlocks₂₁) =
      M.toBlocks₂₁ - M.toBlocks₂₂ * pinv N.toBlocks₂₂ * N.toBlocks₂₁ := by
  obtain ⟨-, hM12, hM21, hM22⟩ := qmf_blocks_symm M (qmf_herm_T M hMh)
  obtain ⟨-, hN12, hN21, hN22⟩ := qmf_blocks_symm N (qmf_herm_T N hNh)
  have hYs := qmf_pinv_symm M.toBlocks₂₂ hM22
  have hXs := qmf_pinv_symm N.toBlocks₂₂ hN22
  obtain ⟨ga, gb⟩ := qmf_ker_left (q := ι) M.toBlocks₂₂ hM22 M.toBlocks₁₂ hMker
  rw [hM12] at gb
  have hcomm : M.toBlocks₂₂ * pinv M.toBlocks₂₂ = pinv M.toBlocks₂₂ * M.toBlocks₂₂ := by
    have := (qmf_pinv_spec M.toBlocks₂₂ hM22).2.2.2
    rw [Matrix.transpose_mul, hYs, hM22] at this
    exact this
  refine ⟨?_, ?_⟩
  · unfold Theta schur
    rw [qmf_qmiForm]
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_neg, hYs, hXs, hM21, hN21]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
      neg_neg, ga, gb]
    abel
  · simp only [Matrix.mul_sub, Matrix.mul_assoc, gb]

section QMFPrelude5
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem qmf_qmiN (N : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (hN : InPi N) (hNs : schur N = 0) :
    qmiForm N (-pinv N.toBlocks₂₂ * N.toBlocks₂₁) = 0 := by
  obtain ⟨hNh, -, -, hkerN⟩ := hN
  obtain ⟨-, hN12, hN21, hN22⟩ := qmf_blocks_symm N (qmf_herm_T N hNh)
  have hXs := qmf_pinv_symm N.toBlocks₂₂ hN22
  obtain ⟨ga, -⟩ := qmf_ker_left (q := ι) N.toBlocks₂₂ hN22 N.toBlocks₁₂ hkerN
  have e : N.toBlocks₁₁ = N.toBlocks₁₂ * (pinv N.toBlocks₂₂ * N.toBlocks₂₁) := by
    have := hNs; unfold schur at this
    rw [← Matrix.mul_assoc]
    exact sub_eq_zero.mp this
  rw [qmf_qmiForm]
  simp only [Matrix.transpose_mul, Matrix.transpose_neg, hXs, hN21, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc, neg_neg, ga]
  rw [e]
  abel

end QMFPrelude5

theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M N : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (hM : InPi M) (hN : InPi N) (hNs : schur N = 0)
    (hsub : ZZero N ⊆ ZSet M) :
    (Theta M N).PosSemidef ∧
    ∀ v : ι → ℝ, schur M *ᵥ v = 0 ↔
      (Theta M N *ᵥ v = 0 ∧
        (M.toBlocks₂₁ - M.toBlocks₂₂ * pinv N.toBlocks₂₂ * N.toBlocks₂₁) *ᵥ v = 0) := by
  have hZ0 : (-pinv N.toBlocks₂₂ * N.toBlocks₂₁) ∈ ZZero N := qmf_qmiN N hN hNs
  have hΘ : (Theta M N).PosSemidef := hsub hZ0
  obtain ⟨hMh, hMneg, -, hMker⟩ := hM
  have hNh := hN.1
  obtain ⟨h47a, h47b⟩ := qmf_eq_4_7 M N hMh hNh hMker
  set D : Matrix κ ι ℝ := pinv M.toBlocks₂₂ * M.toBlocks₂₁ - pinv N.toBlocks₂₂ * N.toBlocks₂₁ with hD
  refine ⟨hΘ, fun v => ?_⟩
  have hΘv : Theta M N *ᵥ v = schur M *ᵥ v + Dᵀ *ᵥ (M.toBlocks₂₂ *ᵥ (D *ᵥ v)) := by
    rw [h47a, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hBv : (M.toBlocks₂₁ - M.toBlocks₂₂ * pinv N.toBlocks₂₂ * N.toBlocks₂₁) *ᵥ v
      = M.toBlocks₂₂ *ᵥ (D *ᵥ v) := by
    rw [← h47b, Matrix.mulVec_mulVec]
  rw [hBv]
  constructor
  · intro hv
    have h1 : v ⬝ᵥ (Theta M N *ᵥ v) = (D *ᵥ v) ⬝ᵥ (M.toBlocks₂₂ *ᵥ (D *ᵥ v)) := by
      rw [hΘv, hv, zero_add, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have h2 : 0 ≤ v ⬝ᵥ (Theta M N *ᵥ v) := by
      simpa using hΘ.dotProduct_mulVec_nonneg v
    have h3 : 0 ≤ (D *ᵥ v) ⬝ᵥ ((-M.toBlocks₂₂) *ᵥ (D *ᵥ v)) := by
      simpa using hMneg.dotProduct_mulVec_nonneg (D *ᵥ v)
    rw [Matrix.neg_mulVec, dotProduct_neg] at h3
    have h4 : star (D *ᵥ v) ⬝ᵥ ((-M.toBlocks₂₂) *ᵥ (D *ᵥ v)) = 0 := by
      rw [Matrix.neg_mulVec, dotProduct_neg, star_trivial]
      linarith
    have h5 := (hMneg.dotProduct_mulVec_zero_iff (D *ᵥ v)).mp h4
    rw [Matrix.neg_mulVec, neg_eq_zero] at h5
    refine ⟨?_, h5⟩
    rw [hΘv, hv, h5, Matrix.mulVec_zero, zero_add]
  · rintro ⟨h1, h2⟩
    rw [hΘv, h2, Matrix.mulVec_zero] at h1
    simpa using h1
