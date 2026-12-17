-- Prove2me | solution 1 for Ma2026.ttheta_props
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:05:26.177604+00:00
-- url     : https://prove2.me/submissions/1f1af7da-dcac-4d8f-82c6-64405f302554

import Mathlib
import Definitions.hex_1e.hex_22.Def_Ma2026_Defs
set_option autoImplicit false

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace Ma2026

theorem phi_half {k : Type*} [Fintype k] (J D : Matrix k k ℝ) (hD : D.PosSemidef) :
    (Phi J D - (1 / 2 : ℝ) • D).PosSemidef := by
  have e : Phi J D - (1 / 2 : ℝ) • D = (1 / 2 : ℝ) • (Jᴴ * D * J) := by
    unfold Phi; rw [conjTranspose_eq_transpose_of_trivial]; rw [smul_add]; abel
  rw [e]
  exact (hD.conjTranspose_mul_mul_same J).smul (by norm_num)

theorem omega_props (k : ℕ) : (Omega k)ᵀ = -Omega k ∧ Omega k * Omega k = -1 := by
  unfold Omega
  have h1 : J0ᵀ = -J0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [J0]
  have h2 : J0 * J0 = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [J0]
  refine ⟨?_, ?_⟩
  · rw [blockDiagonal_transpose]; simp only [h1]
    rw [show (fun _ : Fin k => -J0) = -(fun _ => J0) from rfl, blockDiagonal_neg]
  · rw [← blockDiagonal_mul]; simp only [h2]
    rw [show (fun _ : Fin k => (-1 : Matrix (Fin 2) (Fin 2) ℝ)) = -1 from rfl, blockDiagonal_neg,
      blockDiagonal_one]

theorem lambda_omega (mA mB : ℕ) :
    Lambda mA mB * OmegaAB mA mB * (Lambda mA mB)ᵀ = OmegaTilde mA mB := by
  have hZ : Z0 * J0 * Z0ᵀ = -J0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z0, J0, Matrix.mul_apply, Fin.sum_univ_two]
  unfold Lambda OmegaAB OmegaTilde Omega
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    transpose_one, transpose_zero, blockDiagonal_transpose]
  rw [← blockDiagonal_mul, ← blockDiagonal_mul]
  simp only [hZ]
  rw [show (fun _ : Fin mB => -J0) = -(fun _ => J0) from rfl, blockDiagonal_neg]

theorem cayley {k : Type*} [Fintype k] [DecidableEq k] (V : Matrix k k ℝ) (hV : IsUnit (V + 1)) :
    let H := (V - 1) * (V + 1)⁻¹
    H = 1 - (2 : ℝ) • (V + 1)⁻¹ ∧ IsUnit (1 - H) ∧ V = (1 + H) * (1 - H)⁻¹ := by
  intro H
  have hinv : (V + 1) * (V + 1)⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hV)
  have h1 : H = 1 - (2 : ℝ) • (V + 1)⁻¹ := by
    have : V - 1 = (V + 1) - (2 : ℝ) • 1 := by rw [two_smul]; abel
    simp only [H]; rw [this, Matrix.sub_mul, hinv, smul_mul_assoc, Matrix.one_mul]
  have h2 : 1 - H = (2 : ℝ) • (V + 1)⁻¹ := by rw [h1]; abel
  have hleft : ((1 / 2 : ℝ) • (V + 1)) * (1 - H) = 1 := by
    rw [h2, smul_mul_smul, hinv]; norm_num
  have hinv2 : (1 - H)⁻¹ = (1 / 2 : ℝ) • (V + 1) := inv_eq_left_inv hleft
  have hu : IsUnit (1 - H) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse hleft)
  refine ⟨h1, hu, ?_⟩
  rw [hinv2, h1]
  rw [Matrix.mul_smul, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, smul_mul_assoc,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hV)]
  module

theorem ttheta_props_arch (θ : ℝ) :
    Ttheta θ * (Ttheta θ)ᵀ = 1 ∧ Ttheta θ * Omega4 = -(Omega4 * Ttheta θ) ∧
    Ttheta θ * Ttheta θ =
      !![Real.cos θ, Real.sin θ, 0, 0; -Real.sin θ, Real.cos θ, 0, 0;
         0, 0, Real.cos θ, -Real.sin θ; 0, 0, Real.sin θ, Real.cos θ] := by
  have hs := Real.sin_sq_add_cos_sq θ
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Ttheta, Omega4, Matrix.mul_apply, Fin.sum_univ_four, one_apply] <;>
    first | ring1 | linear_combination hs

theorem ttheta_no_fixed (θ : ℝ) :
    (1 - Ttheta θ).det = 2 - 2 * Real.cos θ ∧
      (0 < θ → θ ≤ Real.pi → ∀ x : Fin 4 → ℝ, Ttheta θ *ᵥ x = x → x = 0) := by
  have hT : 1 - Ttheta θ = !![1, 0, -Real.cos θ, Real.sin θ; 0, 1, Real.sin θ, Real.cos θ;
      -1, 0, 1, 0; 0, 1, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ttheta, one_apply]
  have hdet : (1 - Ttheta θ).det = 2 - 2 * Real.cos θ := by
    rw [hT]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have e1 : (Fin.succAbove (2 : Fin 4) (2 : Fin 3)) = 3 := by decide
    have e2 : (Fin.succAbove (3 : Fin 4) (2 : Fin 3)) = 2 := by decide
    simp only [e1, e2]
    simp
    linear_combination Real.sin_sq_add_cos_sq θ
  refine ⟨hdet, fun h0 hpi x hx => ?_⟩
  have hc : Real.cos θ < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hpi h0
    rwa [Real.cos_zero] at this
  have hne : (1 - Ttheta θ).det ≠ 0 := by rw [hdet]; linarith
  apply Matrix.eq_zero_of_mulVec_eq_zero hne
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hx, sub_self]

theorem williamson_block (ν : ℝ) (hν : 1 ≤ ν) :
    (willBlock ν).det = (ν : ℂ) ^ 2 - 1 ∧
      ((∃ x : Fin 2 → ℂ, x ≠ 0 ∧ willBlock ν *ᵥ x = 0) ↔ ν = 1) := by
  have hdet : (willBlock ν).det = (ν : ℂ) ^ 2 - 1 := by
    simp [willBlock, Matrix.det_fin_two]; ring_nf
  refine ⟨hdet, ?_⟩
  rw [Matrix.exists_mulVec_eq_zero_iff, hdet]
  constructor
  · intro h
    have h' : ((ν ^ 2 - 1 : ℝ) : ℂ) = 0 := by push_cast; exact h
    have h'' : ν ^ 2 - 1 = 0 := by exact_mod_cast h'
    nlinarith
  · rintro rfl; norm_num

section helpers

lemma toC_mul {k : Type*} [Fintype k] (M N : Matrix k k ℝ) : toC (M * N) = toC M * toC N := by
  ext i j; simp [toC, Matrix.mul_apply]

lemma toC_one {k : Type*} [DecidableEq k] : toC (1 : Matrix k k ℝ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [toC, one_apply, h]

lemma toC_neg {k : Type*} (M : Matrix k k ℝ) : toC (-M) = -toC M := by ext i j; simp [toC]

lemma toC_sub {k : Type*} (M N : Matrix k k ℝ) : toC (M - N) = toC M - toC N := by ext i j; simp [toC]

lemma conjTranspose_toC {k : Type*} (M : Matrix k k ℝ) : (toC M)ᴴ = toC Mᵀ := by
  ext i j; simp [toC, conjTranspose_apply]

lemma map_star_toC {k : Type*} (M : Matrix k k ℝ) : (toC M).map star = toC M := by
  ext i j; simp [toC]

lemma posSemidef_of_toC {k : Type*} [Fintype k] (M : Matrix k k ℝ) (h : (toC M).PosSemidef) : M.PosSemidef := by
  have hH : M.IsHermitian := by
    ext i j
    have := congrFun (congrFun h.isHermitian i) j
    simp [toC, conjTranspose_apply] at this
    simp [conjTranspose_apply]; exact_mod_cast this
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH (fun x => ?_)
  have hx := h.dotProduct_mulVec_nonneg (fun i => (x i : ℂ))
  have e : star (fun i => (x i : ℂ)) ⬝ᵥ toC M *ᵥ (fun i => (x i : ℂ)) =
      ((star x ⬝ᵥ M *ᵥ x : ℝ) : ℂ) := by
    simp [toC, dotProduct, mulVec, Finset.mul_sum]
  rw [e] at hx
  exact_mod_cast hx

end helpers

theorem proj_P {k : Type*} [Fintype k] [DecidableEq k] (J : Matrix k k ℝ) (hJt : Jᵀ = -J)
    (hJ2 : J * J = -1) :
    let P : Matrix k k ℂ := (1 / 2 : ℂ) • (1 - Complex.I • toC J)
    P * P = P ∧ Pᴴ = P ∧ P.map star = 1 - P := by
  intro P
  have hCC : toC J * toC J = -1 := by rw [← toC_mul, hJ2, toC_neg, toC_one]
  have hCt : (toC J)ᴴ = -toC J := by rw [conjTranspose_toC, hJt, toC_neg]
  have hs : star (1 / 2 : ℂ) = 1 / 2 := by simp
  have hI : star Complex.I = -Complex.I := by simp
  refine ⟨?_, ?_, ?_⟩
  · simp only [P, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
      smul_mul_assoc, mul_smul_comm, hCC, smul_smul]
    match_scalars <;>
      first
        | ring1
        | linear_combination (-1 / 4 : ℂ) * Complex.I_sq
  · simp only [P, conjTranspose_smul, conjTranspose_sub, conjTranspose_one, hCt, hs, hI]
    module
  · have e : P.map star = (1 / 2 : ℂ) • (1 + Complex.I • toC J) := by
      simp only [P]; ext i j; by_cases h : i = j <;> simp [toC, one_apply, h, map_ofNat]
    rw [e]; simp only [P]; module

theorem conj_majorant {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (hA : A.IsHermitian) (X : Matrix n n ℝ) (hX : X.IsSymm) (h : (toC X - A).PosSemidef) :
    (toC X - A.map star).PosSemidef := by
  have e : toC X - A.map star = (toC X - A)ᵀ := by
    ext i j
    have h1 := hA.apply j i
    have h2 : X i j = X j i := by rw [← hX.apply]
    simp [toC, transpose_apply, ← h1, h2]
  rw [e]; exact h.transpose

theorem real_least {n : Type*} [Fintype n] [DecidableEq n] (R : Matrix n n ℝ) (hR : R.IsSymm) :
    IsRealMajorant (toC R) (toC R) R ∧
      ∀ X : Matrix n n ℝ, IsRealMajorant (toC R) (toC R) X → (X - R).PosSemidef := by
  refine ⟨⟨hR, by rw [sub_self]; exact PosSemidef.zero, by rw [sub_self]; exact PosSemidef.zero⟩,
    fun X hX => ?_⟩
  apply posSemidef_of_toC
  rw [toC_sub]; exact hX.2.1

theorem cov_posDef (k : ℕ) (V : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℝ) (hV : V.IsSymm)
    (h : (toC V + Complex.I • toC (Omega k)).PosSemidef) : V.PosDef := by
  set Ω := Omega k with hΩdef
  have hΩt : Ωᵀ = -Ω := (omega_props k).1
  have hΩ2 : Ω * Ω = -1 := (omega_props k).2
  -- complex helpers
  have hmv : ∀ (M : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℝ) (x : Fin 2 × Fin k → ℝ),
      toC M *ᵥ (fun i => (x i : ℂ)) = fun i => ((M *ᵥ x) i : ℂ) := by
    intro M x; ext i; simp [toC, mulVec, dotProduct]
  have hdot : ∀ (u w : Fin 2 × Fin k → ℝ),
      star (fun i => (u i : ℂ)) ⬝ᵥ (fun i => (w i : ℂ)) = ((u ⬝ᵥ w : ℝ) : ℂ) := by
    intro u w; simp [dotProduct]
  -- V is PSD
  have hT : (toC V - Complex.I • toC Ω).PosSemidef := by
    have e : toC V - Complex.I • toC Ω = (toC V + Complex.I • toC Ω)ᵀ := by
      ext i j
      have h1 : V j i = V i j := by rw [← hV.apply]
      have h2 : Ω j i = -Ω i j := by
        have := congrFun (congrFun hΩt i) j; simp [transpose_apply] at this; exact this
      simp [toC, transpose_apply, h1, h2, sub_eq_add_neg]
    rw [e]; exact h.transpose
  have hsum : ((2 : ℝ) • toC V).PosSemidef := by
    have := h.add hT
    convert this using 1
    rw [two_smul]; abel_nf
  have hVc : (toC V).PosSemidef := by
    have := hsum.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    convert this using 1; rw [smul_smul]; norm_num
  have hVpsd : V.PosSemidef := by
    have hH : V.IsHermitian := by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hV
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH (fun x => ?_)
    have hx := hVc.dotProduct_mulVec_nonneg (fun i => (x i : ℂ))
    rw [hmv, hdot] at hx
    exact_mod_cast hx
  -- kernel is trivial
  rw [hVpsd.posDef_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨x, hx0, hVx⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 hdet
  have hskew : x ⬝ᵥ Ω *ᵥ x = 0 := by
    have e1 : Ω *ᵥ x = -(x ᵥ* Ω) := by
      rw [← mulVec_transpose, hΩt, neg_mulVec, neg_neg]
    have e2 : x ⬝ᵥ (x ᵥ* Ω) = x ⬝ᵥ Ω *ᵥ x := by
      rw [dotProduct_comm, ← dotProduct_mulVec]
    have : x ⬝ᵥ Ω *ᵥ x = -(x ⬝ᵥ Ω *ᵥ x) := by
      conv_lhs => rw [e1]
      rw [dotProduct_neg, e2]
    linarith
  set z : Fin 2 × Fin k → ℂ := fun i => (x i : ℂ) with hz
  have hq : star z ⬝ᵥ (toC V + Complex.I • toC Ω) *ᵥ z = 0 := by
    rw [add_mulVec, smul_mulVec, hmv, hmv, dotProduct_add, dotProduct_smul, hdot, hdot,
      hVx]
    simp [hskew]
  have hk := (h.dotProduct_mulVec_zero_iff z).1 hq
  rw [add_mulVec, smul_mulVec, hmv, hmv, hVx] at hk
  have hΩx : Ω *ᵥ x = 0 := by
    ext i
    have := congrFun hk i
    simp at this
    exact_mod_cast this
  apply hx0
  have : x = -((Ω * Ω) *ᵥ x) := by rw [hΩ2, neg_mulVec, one_mulVec, neg_neg]
  rw [this, ← mulVec_mulVec, hΩx, mulVec_zero, neg_zero]

open scoped MatrixOrder in
theorem trace_mul_zero {n : Type*} [Fintype n] [DecidableEq n] (M N : Matrix n n ℂ)
    (hM : M.PosSemidef) (hN : N.PosSemidef) (h : (M * N).trace = 0) : M * N = 0 := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hN.nonneg
  simp only [star_eq_conjTranspose] at h ⊢
  have hBC : B * Cᴴ = 0 := by
    rw [← trace_conjTranspose_mul_self_eq_zero_iff]
    have e : (B * Cᴴ)ᴴ * (B * Cᴴ) = C * (Bᴴ * B * Cᴴ) := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [e, trace_mul_comm, ← h]
    simp only [Matrix.mul_assoc]
  calc Bᴴ * B * (Cᴴ * C) = Bᴴ * (B * Cᴴ) * C := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hBC, Matrix.mul_zero, Matrix.zero_mul]

end Ma2026

open Matrix
open scoped ComplexOrder

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Ma2026 in
theorem solution (θ : ℝ) :
    Ttheta θ * (Ttheta θ)ᵀ = 1 ∧ Ttheta θ * Omega4 = -(Omega4 * Ttheta θ) ∧
    Ttheta θ * Ttheta θ =
      !![Real.cos θ, Real.sin θ, 0, 0; -Real.sin θ, Real.cos θ, 0, 0;
         0, 0, Real.cos θ, -Real.sin θ; 0, 0, Real.sin θ, Real.cos θ] := by
  apply Ma2026.ttheta_props_arch <;> assumption
