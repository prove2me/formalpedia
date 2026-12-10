-- Prove2me | solution 2 for YmActionUniversality.mul_le_mul_left_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:50:08.36853+00:00
-- url     : https://prove2.me/submissions/34ea4afc-a085-4b1c-a28d-b5d1768ba1d2

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH
import Theorems.hex_cd.hex_26.Thm_YmActionUniversality_le_add_right_pure

open YmActionUniversality

theorem solution (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b := by
  induction h with
  | refl => exact Nat.le_refl (k * a)
  | @step m _ ih => exact Nat.le_trans ih (le_add_right_pure (k * m) k)
