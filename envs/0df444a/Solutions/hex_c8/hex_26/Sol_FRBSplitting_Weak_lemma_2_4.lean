-- Prove2me | solution 1 for FRBSplitting.Weak.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:11:11.23371+00:00
-- url     : https://prove2.me/submissions/3576599d-0a32-4723-80df-58a02c6d06bc

import Mathlib
import Definitions.hex_a9.hex_a1.Def_ThreeOpSplitting_Accel_MonotoneOperators
import Definitions.hex_bc.hex_ef.Def_FRBSplitting_Weak_Setting

set_option autoImplicit false
set_option maxHeartbeats 800000
open InnerProductSpace ThreeOpSplitting.Accel FRBSplitting.Weak

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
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
