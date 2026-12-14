-- Prove2me | solution 1 for NaiveFS.Multinomial.claim_w_ge_v
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:06:07.306788+00:00
-- url     : https://prove2.me/submissions/7b4c92d8-b310-40e2-8261-6bb4c8dd299e

import Mathlib
import Definitions.hex_7a.hex_d4.Def_NaiveFS_Multinomial_Model
import Definitions.hex_50.hex_7f.Def_NaiveFS_Multinomial_Dual

open NaiveFS.Multinomial

theorem solution {m : ℕ} (fp fm : Fin m → ℝ) (hfp : ∀ i, 0 < fp i) (hfm : ∀ i, 0 < fm i)
    (mup mum : ℝ) (hmup : 0 < mup) (hmum : 0 < mum) (i : Fin m) :
    vmu fp fm mup mum i ≤ wmu fp fm mup mum i := by
  let t := (fp i + fm i) / (mup + mum)
  have ht : 0 < t := div_pos (add_pos (hfp i) (hfm i)) (add_pos hmup hmum)
  have bound (x μ : ℝ) (hx : 0 < x) (hμ : 0 < μ) :
      x * (Real.log t - Real.log (x / μ)) ≤ t * μ - x := by
    rw [← Real.log_div ht.ne' (div_pos hx hμ).ne']
    calc
      _ ≤ x * (t / (x / μ) - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
          (div_pos ht (div_pos hx hμ))) hx.le
      _ = t * μ - x := by
        rw [mul_sub, mul_one, div_div_eq_mul_div, mul_div_cancel₀ _ hx.ne']
  have balance : t * (mup + mum) = fp i + fm i :=
    div_mul_cancel₀ _ (add_pos hmup hmum).ne'
  unfold vmu wmu
  linarith only [bound (fp i) mup (hfp i) hmup, bound (fm i) mum (hfm i) hmum, balance]
