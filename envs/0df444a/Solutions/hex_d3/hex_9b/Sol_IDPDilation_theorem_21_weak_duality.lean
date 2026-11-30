-- Prove2me | solution 1 for IDPDilation.theorem_21_weak_duality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:23.585422+00:00
-- url     : https://prove2.me/submissions/3623a67e-b0fe-474d-ae75-c8e9c5be8884

import Mathlib

lemma wd_main {mR k nR : ℕ} (X : Matrix (Fin mR) (Fin nR) ℝ)
    (Y : Matrix (Fin k) (Fin nR) ℝ) (bR : Fin mR → ℝ) (uR c : Fin nR → ℝ)
    (y : Fin k → ℝ) (x : Fin nR → ℝ) (hX : X.mulVec x = bR) (hY : Y.mulVec x = y)
    (h0 : 0 ≤ x) (hu : x ≤ uR) (zX : Fin mR → ℝ) (zY : Fin k → ℝ) (zu : Fin nR → ℝ)
    (hzu : zu ≤ 0) (hP : X.transpose.mulVec zX + Y.transpose.mulVec zY + zu ≤ c) :
    bR ⬝ᵥ zX + y ⬝ᵥ zY + uR ⬝ᵥ zu ≤ c ⬝ᵥ x := by
  have e1 : bR ⬝ᵥ zX = x ⬝ᵥ X.transpose.mulVec zX := by
    rw [← hX, Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec,
      dotProduct_comm]
  have e2 : y ⬝ᵥ zY = x ⬝ᵥ Y.transpose.mulVec zY := by
    rw [← hY, Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec,
      dotProduct_comm]
  rw [e1, e2]
  have key : x ⬝ᵥ X.transpose.mulVec zX + x ⬝ᵥ Y.transpose.mulVec zY + uR ⬝ᵥ zu =
      x ⬝ᵥ (X.transpose.mulVec zX + Y.transpose.mulVec zY + zu) + (uR - x) ⬝ᵥ zu := by
    simp only [dotProduct_add, sub_dotProduct]
    ring
  rw [key]
  have t1 : x ⬝ᵥ (X.transpose.mulVec zX + Y.transpose.mulVec zY + zu) ≤ x ⬝ᵥ c := by
    unfold dotProduct
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hP j) (h0 j)
  have t2 : (uR - x) ⬝ᵥ zu ≤ 0 := by
    unfold dotProduct
    apply Finset.sum_nonpos
    intro j _
    have a := hu j
    have b := hzu j
    simp only [Pi.sub_apply, Pi.zero_apply] at a b ⊢
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) b
  rw [dotProduct_comm c x]
  linarith

theorem solution {mR k nR : ℕ} (X : Matrix (Fin mR) (Fin nR) ℝ)
    (Y : Matrix (Fin k) (Fin nR) ℝ) (bR : Fin mR → ℝ) (uR c : Fin nR → ℝ)
    (y : Fin k → ℝ) (x : Fin nR → ℝ) (hX : X.mulVec x = bR) (hY : Y.mulVec x = y)
    (h0 : 0 ≤ x) (hu : x ≤ uR) (zX : Fin mR → ℝ) (zY : Fin k → ℝ) (zu : Fin nR → ℝ)
    (hzu : zu ≤ 0) :
    (X.transpose.mulVec zX + Y.transpose.mulVec zY + zu ≤ c →
      bR ⬝ᵥ zX + y ⬝ᵥ zY + uR ⬝ᵥ zu ≤ c ⬝ᵥ x) ∧
    (X.transpose.mulVec zX + Y.transpose.mulVec zY + zu ≤ 0 →
      bR ⬝ᵥ zX + y ⬝ᵥ zY + uR ⬝ᵥ zu ≤ 0) := by
  refine ⟨wd_main X Y bR uR c y x hX hY h0 hu zX zY zu hzu, fun hP => ?_⟩
  have := wd_main X Y bR uR 0 y x hX hY h0 hu zX zY zu hzu hP
  simpa using this
