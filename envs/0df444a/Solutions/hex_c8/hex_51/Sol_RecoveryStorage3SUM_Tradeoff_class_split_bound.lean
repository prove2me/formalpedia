-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.class_split_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:44:31.44913+00:00
-- url     : https://prove2.me/submissions/0c7415a9-9a69-464e-8b60-5dac0e46f6b2

import Mathlib
set_option autoImplicit false
theorem solution (M : Finset (ℤ × ℤ)) (c : ℤ) (θ : ℕ)
    (h1 : (M.filter (fun x => x.1 + x.2 = c)).card ≤ θ)
    (h2 : (M.filter (fun x => x.1 + x.2 ≠ c)).card ≤ θ) :
    M.card ≤ 2 * θ := by
  have := Finset.card_filter_add_card_filter_not (s := M) (fun x : ℤ × ℤ => x.1 + x.2 = c)
  have h2' : (M.filter (fun x => ¬ (x.1 + x.2 = c))).card ≤ θ := h2
  omega
