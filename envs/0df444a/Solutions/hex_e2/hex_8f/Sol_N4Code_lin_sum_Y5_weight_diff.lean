-- Prove2me | solution 1 for N4Code.lin_sum_Y5_weight_diff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:40:06.802473+00:00
-- url     : https://prove2.me/submissions/f1e4fc0a-4580-4872-bc7d-9c55a41d3292

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_b9.hex_8e.Thm_N4Code_lin_y_rel_5
import Theorems.hex_1d.hex_02.Thm_N4Code_dCode_le
import Theorems.hex_c1.hex_09.Thm_N4Code_weight_succ_diff


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C C' : Code n) (t : Fin n) (hcol : C t = col3)
    (hcol' : C' t = col5) (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (∑ y ∈ Finset.univ.filter (linY5 C t),
        (weight n ε (dCode C y + 1) - weight n ε (dCode C y))) =
      -((1 - ε) ^ n * (1 - ε / (1 - ε)) *
          ∑ y ∈ Finset.univ.filter (linY5 C t), (ε / (1 - ε)) ^ (dCode C y)) := by
  calc
    (∑ y ∈ Finset.univ.filter (linY5 C t),
        (weight n ε (dCode C y + 1) - weight n ε (dCode C y)))
        = ∑ y ∈ Finset.univ.filter (linY5 C t),
            -((1 - ε) ^ n * (1 - ε / (1 - ε)) * (ε / (1 - ε)) ^ (dCode C y)) := by
          apply Finset.sum_congr rfl
          intro y hy
          have h5 : linY5 C t y := (Finset.mem_filter.mp hy).2
          have hdn : dCode C y < n := by
            have h := (lin_y_rel_5 C C' t hcol hcol' hsame h5).1
            have hle := dCode_le C' (flipBit t y)
            omega
          exact weight_succ_diff (n := n) (ε := ε) hε0 hε1 (d := dCode C y) hdn
    _ = -((1 - ε) ^ n * (1 - ε / (1 - ε)) *
          ∑ y ∈ Finset.univ.filter (linY5 C t), (ε / (1 - ε)) ^ (dCode C y)) := by
          rw [Finset.sum_neg_distrib]
          rw [Finset.mul_sum]
end N4Code
