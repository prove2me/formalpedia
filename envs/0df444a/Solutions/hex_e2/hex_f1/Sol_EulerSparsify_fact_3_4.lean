-- Prove2me | solution 1 for EulerSparsify.fact_3_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T14:12:39.098512+00:00
-- url     : https://prove2.me/submissions/13b22a60-1009-4c6b-8213-5061523084b6

import Mathlib
import Definitions.hex_22.hex_10.Def_EulerSparsify_DiGraph_dirLap
import Definitions.hex_0e.hex_e3.Def_EulerSparsify_sqrtPinv
import Definitions.hex_32.hex_32.Def_LiqPremiaEq_opNorm

set_option autoImplicit false

namespace EulerSparsify

section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem es34_diag_H (G : DiGraph V E) :
    G.Hmat.transpose * G.wMat * G.Hmat = Matrix.diagonal (G.Hmat.transpose.mulVec G.w) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, DiGraph.Hmat, DiGraph.wMat,
    Matrix.of_apply, Matrix.diagonal_apply, Matrix.mulVec, dotProduct]
  by_cases hij : i = j
  · subst hij
    simp only [if_true]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single e]
    · simp only [if_true]; split_ifs <;> ring
    · intro b _ hb; simp [hb]
    · simp
  · simp only [hij, if_false]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [Finset.sum_eq_single e]
    · simp only [if_true]; split_ifs with h1 h2 <;> first | (exact absurd (h1.symm.trans h2) hij) | ring
    · intro b _ hb; simp [hb]
    · simp

theorem es34_diag_T (G : DiGraph V E) :
    G.Tmat.transpose * G.wMat * G.Tmat = Matrix.diagonal (G.Tmat.transpose.mulVec G.w) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, DiGraph.Tmat, DiGraph.wMat,
    Matrix.of_apply, Matrix.diagonal_apply, Matrix.mulVec, dotProduct]
  by_cases hij : i = j
  · subst hij
    simp only [if_true]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single e]
    · simp only [if_true]; split_ifs <;> ring
    · intro b _ hb; simp [hb]
    · simp
  · simp only [hij, if_false]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [Finset.sum_eq_single e]
    · simp only [if_true]; split_ifs with h1 h2 <;> first | (exact absurd (h1.symm.trans h2) hij) | ring
    · intro b _ hb; simp [hb]
    · simp

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem es34_wMat_transpose (G : DiGraph V E) : G.wMat.transpose = G.wMat := by
  simp [DiGraph.wMat]

theorem es34_lap_eq (G : DiGraph V E) :
    G.lap = G.dirLap + G.dirLap.transpose - Matrix.diagonal (G.incMat.transpose.mulVec G.w) := by
  have hH := es34_diag_H G
  have hT := es34_diag_T G
  have hB : G.incMat.transpose.mulVec G.w =
      G.Hmat.transpose.mulVec G.w - G.Tmat.transpose.mulVec G.w := by
    simp [DiGraph.incMat, Matrix.transpose_sub, Matrix.sub_mulVec]
  have hd : ∀ a b : V → ℝ, Matrix.diagonal (a - b) = Matrix.diagonal a - Matrix.diagonal b := by
    intro a b; ext i j; by_cases h : i = j <;> simp [Matrix.diagonal_apply, h]
  rw [hB, hd, ← hH, ← hT]
  simp only [DiGraph.lap, DiGraph.dirLap, DiGraph.incMat, Matrix.transpose_mul,
    Matrix.transpose_sub, Matrix.transpose_transpose, es34_wMat_transpose]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

end

theorem es34_sym {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    (sqrtPinv M).transpose = sqrtPinv M := by
  unfold sqrtPinv WassersteinDRO.Shrinkage.psdSqrt
  split_ifs with h
  · have := h.choose_spec.1.isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact this
  · simp

end EulerSparsify

open EulerSparsify in
/-- Fact 3.4 (Peng–Sachdeva–Zhang–Zhao). -/
theorem solution {V E F : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F] (G : DiGraph V E) (H : DiGraph V F)
    (hG : ∀ e, 0 ≤ G.w e) (hH : ∀ f, 0 ≤ H.w f)
    (hB : G.incMat.transpose.mulVec G.w = H.incMat.transpose.mulVec H.w) :
    LiqPremiaEq.opNorm (sqrtPinv G.lap * (G.lap - H.lap) * sqrtPinv G.lap) ≤
      2 * LiqPremiaEq.opNorm (sqrtPinv G.lap * (G.dirLap - H.dirLap) * sqrtPinv G.lap) := by
  set S := sqrtPinv G.lap
  set X := G.dirLap - H.dirLap
  have hdiff : G.lap - H.lap = X + X.transpose := by
    rw [es34_lap_eq G, es34_lap_eq H, hB]
    simp only [X, Matrix.transpose_sub]
    abel
  have hS : S.transpose = S := es34_sym _
  have hsplit : S * (G.lap - H.lap) * S = S * X * S + (S * X * S).transpose := by
    rw [hdiff, Matrix.mul_add, Matrix.add_mul]
    congr 1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hS, Matrix.mul_assoc]
  open scoped Matrix.Norms.L2Operator in
  have key : ∀ A : Matrix V V ℝ, LiqPremiaEq.opNorm A = ‖A‖ := fun A => rfl
  rw [key, key, hsplit]
  open scoped Matrix.Norms.L2Operator in
  calc ‖S * X * S + (S * X * S).transpose‖ ≤ ‖S * X * S‖ + ‖(S * X * S).transpose‖ :=
        norm_add_le _ _
    _ = ‖S * X * S‖ + ‖Matrix.conjTranspose (S * X * S)‖ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    _ = 2 * ‖S * X * S‖ := by rw [Matrix.l2_opNorm_conjTranspose]; ring

#print axioms solution
