-- Prove2me | solution 1 for N4Code.prod_gt_prod_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:42:14.013267+00:00
-- url     : https://prove2.me/submissions/692dd7bb-2c33-45a4-9319-7d504014654b

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_0c.hex_66.Thm_N4Code_prod_pos_of_pos

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution (n : ℕ) (r1 r2 : ℕ → ℚ) (hn : 0 < n)
    (h : ∀ j, j < n → 0 < r2 j ∧ r2 j < r1 j) :
    (∏ j ∈ Finset.range n, r1 j) > (∏ j ∈ Finset.range n, r2 j) := by
  induction n with
  | zero => exfalso; omega
  | succ n ih =>
      by_cases hn0 : n = 0
      · subst n
        simp
        exact (h 0 (by omega)).2
      · have hprev : 0 < n := Nat.pos_of_ne_zero hn0
        have hlt1 : (∏ j ∈ Finset.range n, r1 j) > (∏ j ∈ Finset.range n, r2 j) :=
          ih hprev (fun j hj => h j (by omega))
        have hrn1 : 0 < r1 n := lt_trans (h n (by omega)).1 (h n (by omega)).2
        have hrn2 : 0 < r2 n := (h n (by omega)).1
        have hgtn : r2 n < r1 n := (h n (by omega)).2
        have hprod2 : 0 < ∏ j ∈ Finset.range n, r2 j :=
          prod_pos_of_pos n r2 (fun j hj => (h j (by omega)).1)
        have h1 : (∏ j ∈ Finset.range n, r2 j) * r1 n <
            (∏ j ∈ Finset.range n, r1 j) * r1 n :=
          mul_lt_mul_of_pos_right hlt1 hrn1
        have h2 : (∏ j ∈ Finset.range n, r2 j) * r2 n <
            (∏ j ∈ Finset.range n, r2 j) * r1 n :=
          mul_lt_mul_of_pos_left hgtn hprod2
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        exact lt_trans h2 h1
end N4Code
