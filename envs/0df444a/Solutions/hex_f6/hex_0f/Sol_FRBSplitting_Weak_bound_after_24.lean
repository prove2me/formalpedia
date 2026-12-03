-- Prove2me | solution 1 for FRBSplitting.Weak.bound_after_24
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:12:05.052166+00:00
-- url     : https://prove2.me/submissions/90247986-d017-464a-9595-652abde78b15

import Mathlib
import Definitions.hex_a9.hex_a1.Def_ThreeOpSplitting_Accel_MonotoneOperators
import Definitions.hex_bc.hex_ef.Def_FRBSplitting_Weak_Setting

set_option autoImplicit false
set_option maxHeartbeats 800000
open InnerProductSpace ThreeOpSplitting.Accel FRBSplitting.Weak

namespace P2MRuntimeFRB

theorem step_descent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H → Set H) (B : H → H) (J : ℝ → H → H) (L ε : ℝ)
    (hA : IsMonotoneOp A)
    (hJ : IsResolventFamily A J)
    (hBm : IsMonotoneFun B)
    (hL : 0 < L) (hBL : IsLipschitzOp L B)
    (hε : 0 < ε) (lam : ℕ → ℝ) (hlam : ∀ j, ε ≤ lam j ∧ lam j ≤ (1 - 2 * ε) / (2 * L))
    (x : ℕ → H) (hrun : IsFRBRun J B lam x)
    (xs : H) (hxs : xs ∈ zeroSet A B) :
    ∀ k : ℕ, ‖x (k + 2) - xs‖ ^ 2 + 2 * lam (k + 1) * ⟪B (x (k + 2)) - B (x (k + 1)), xs - x (k + 2)⟫_ℝ
        + (1 / 2 + ε) * ‖x (k + 2) - x (k + 1)‖ ^ 2
      ≤ ‖x (k + 1) - xs‖ ^ 2 + 2 * lam k * ⟪B (x (k + 1)) - B (x k), xs - x (k + 1)⟫_ℝ
        + 1 / 2 * ‖x (k + 1) - x k‖ ^ 2 := by
  intro k
  let a := x k
  let b := x (k + 1)
  let c := x (k + 2)
  let t := lam (k + 1)
  let s := lam k
  have ht : 0 < t := lt_of_lt_of_le hε (hlam (k + 1)).1
  have hs : 0 ≤ s := le_trans hε.le (hlam k).1
  have ht0 : t ≠ 0 := ne_of_gt ht
  have he : c = J t (b - t • B b - s • (B b - B a)) := hrun k
  have hr : t⁻¹ • (b - t • B b - s • (B b - B a) - c) ∈ A c := by
    simpa only [← he] using
      hJ t ht (b - t • B b - s • (B b - B a))
  have hm := hA c xs (t⁻¹ • (b - t • B b - s • (B b - B a) - c))
    (-B xs) hr hxs
  have hscaled :
      0 ≤ ⟪c - xs, b - c - t • (B b - B xs) - s • (B b - B a)⟫_ℝ := by
    calc
      0 ≤ t * ⟪c - xs,
          t⁻¹ • (b - t • B b - s • (B b - B a) - c) - -B xs⟫_ℝ :=
        mul_nonneg ht.le hm
      _ = ⟪c - xs, b - c - t • (B b - B xs) - s • (B b - B a)⟫_ℝ := by
        rw [← real_inner_smul_right]
        congr 1
        rw [smul_sub, smul_smul, mul_inv_cancel₀ ht0, one_smul]
        simp only [smul_sub, smul_neg]
        abel
  have hbm : 0 ≤ t * ⟪c - xs, B c - B xs⟫_ℝ :=
    mul_nonneg ht.le (hBm c xs)
  have hstep : ‖c - xs‖ ^ 2 + 2 * t * ⟪B c - B b, xs - c⟫_ℝ + ‖c - b‖ ^ 2
      ≤ ‖b - xs‖ ^ 2 + 2 * s * ⟪B b - B a, xs - b⟫_ℝ
        + 2 * s * ⟪B b - B a, b - c⟫_ℝ := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm] at hscaled hbm ⊢
    nlinarith only [hscaled, hbm]
  have hsl : s * L ≤ 1 / 2 - ε := by
    have hh := (le_div_iff₀ (show 0 < 2 * L by positivity)).mp (hlam k).2
    change s * (2 * L) ≤ 1 - 2 * ε at hh
    linarith
  have hcoef0 : 0 ≤ 1 / 2 - ε := (mul_nonneg hs hL.le).trans hsl
  have hi : ⟪B b - B a, b - c⟫_ℝ ≤ L * ‖b - a‖ * ‖c - b‖ := by
    calc
      _ ≤ ‖B b - B a‖ * ‖b - c‖ := real_inner_le_norm _ _
      _ ≤ (L * ‖b - a‖) * ‖b - c‖ :=
        mul_le_mul_of_nonneg_right (hBL b a) (norm_nonneg _)
      _ = L * ‖b - a‖ * ‖c - b‖ := by rw [norm_sub_rev b c]
  have hmul := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2 * s by positivity)
  have hcoef := mul_le_mul_of_nonneg_right hsl
    (show 0 ≤ 2 * ‖b - a‖ * ‖c - b‖ by positivity)
  have hy0 : 2 * ‖b - a‖ * ‖c - b‖ ≤ ‖b - a‖ ^ 2 + ‖c - b‖ ^ 2 := by
    nlinarith only [sq_nonneg (‖b - a‖ - ‖c - b‖)]
  have hy := mul_le_mul_of_nonneg_left hy0 hcoef0
  have hcross : 2 * s * ⟪B b - B a, b - c⟫_ℝ ≤
      (1 / 2 - ε) * (‖b - a‖ ^ 2 + ‖c - b‖ ^ 2) := by
    nlinarith only [hmul, hcoef, hy]
  change ‖c - xs‖ ^ 2 + 2 * t * ⟪B c - B b, xs - c⟫_ℝ
      + (1 / 2 + ε) * ‖c - b‖ ^ 2
    ≤ ‖b - xs‖ ^ 2 + 2 * s * ⟪B b - B a, xs - b⟫_ℝ + 1 / 2 * ‖b - a‖ ^ 2
  nlinarith only [hstep, hcross, mul_nonneg hε.le (sq_nonneg ‖b - a‖)]

end P2MRuntimeFRB

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H → Set H) (B : H → H) (J : ℝ → H → H) (L ε : ℝ)
    (hA : IsMonotoneOp A)
    (hJ : IsResolventFamily A J)
    (hBm : IsMonotoneFun B)
    (hL : 0 < L) (hBL : IsLipschitzOp L B)
    (hε : 0 < ε) (lam : ℕ → ℝ) (hlam : ∀ j, ε ≤ lam j ∧ lam j ≤ (1 - 2 * ε) / (2 * L))
    (x : ℕ → H) (hrun : IsFRBRun J B lam x)
    (xs : H) (hxs : xs ∈ zeroSet A B) :
    ∀ k : ℕ, 1 / 2 * ‖x (k + 2) - xs‖ ^ 2
        + ε * ∑ i ∈ Finset.range (k + 1), ‖x (i + 2) - x (i + 1)‖ ^ 2
      ≤ ‖x 1 - xs‖ ^ 2 + 2 * lam 0 * ⟪B (x 1) - B (x 0), xs - x 1⟫_ℝ + 1 / 2 * ‖x 1 - x 0‖ ^ 2 := by
  let E : ℕ → ℝ := fun j =>
    ‖x (j + 1) - xs‖ ^ 2
      + 2 * lam j * ⟪B (x (j + 1)) - B (x j), xs - x (j + 1)⟫_ℝ
      + 1 / 2 * ‖x (j + 1) - x j‖ ^ 2
  have hdes : ∀ j : ℕ,
      E (j + 1) + ε * ‖x (j + 2) - x (j + 1)‖ ^ 2 ≤ E j := by
    intro j
    have hh := P2MRuntimeFRB.step_descent A B J L ε hA hJ hBm hL hBL
      hε lam hlam x hrun xs hxs j
    dsimp only [E]
    simp only [Nat.add_assoc]
    nlinarith only [hh]
  have hcoercive : ∀ j : ℕ, 1 / 2 * ‖x (j + 1) - xs‖ ^ 2 ≤ E j := by
    intro j
    let a := x j
    let b := x (j + 1)
    have hmu : 0 ≤ lam j := (le_of_lt hε).trans (hlam j).1
    have hmuL : lam j * L ≤ 1 / 2 := by
      have hh := (le_div_iff₀ (show 0 < 2 * L by positivity)).mp (hlam j).2
      nlinarith only [hh, hε]
    have hcs := abs_real_inner_le_norm (B b - B a) (xs - b)
    rw [norm_sub_rev xs b] at hcs
    have habs : |⟪B b - B a, xs - b⟫_ℝ| ≤ L * ‖b - a‖ * ‖b - xs‖ :=
      hcs.trans (mul_le_mul_of_nonneg_right (hBL b a) (norm_nonneg _))
    have hi := neg_le_of_abs_le habs
    have hmul := mul_le_mul_of_nonneg_left hi
      (show 0 ≤ 2 * lam j by positivity)
    have hcoef := mul_le_mul_of_nonneg_right hmuL
      (show 0 ≤ 2 * ‖b - a‖ * ‖b - xs‖ by positivity)
    change 1 / 2 * ‖b - xs‖ ^ 2 ≤
      ‖b - xs‖ ^ 2 + 2 * lam j * ⟪B b - B a, xs - b⟫_ℝ + 1 / 2 * ‖b - a‖ ^ 2
    nlinarith only [hmul, hcoef, sq_nonneg (‖b - a‖ - ‖b - xs‖)]
  have htel : ∀ n : ℕ,
      E n + ε * ∑ i ∈ Finset.range n, ‖x (i + 2) - x (i + 1)‖ ^ 2 ≤ E 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hh := hdes n
      nlinarith only [ih, hh]
  intro k
  have hh := htel (k + 1)
  have hlo := hcoercive (k + 1)
  change 1 / 2 * ‖x (k + 2) - xs‖ ^ 2
      + ε * ∑ i ∈ Finset.range (k + 1), ‖x (i + 2) - x (i + 1)‖ ^ 2 ≤ E 0
  nlinarith only [hh, hlo]
