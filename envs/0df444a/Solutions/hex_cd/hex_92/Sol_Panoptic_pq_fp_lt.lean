-- Prove2me | solution 1 for Panoptic.pq_fp_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:05:56.279047+00:00
-- url     : https://prove2.me/submissions/e2eb38c3-2753-4ac1-9477-66589e882bcd

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Theorems.hex_f4.hex_20.Thm_Panoptic_pq_def

set_option autoImplicit true
open Panoptic
namespace Panoptic
theorem _root_.solution (s : ℝ) (n fp fn : ℕ) (hs : 0 < s) (hd : 0 < den n fp fn) :
    pq s n (fp + 1) fn < pq s n fp fn := by
  have hden : den n (fp + 1) fn = den n fp fn + 1 / 2 := by
    unfold den; push_cast; ring
  have hd2 : (0 : ℝ) < den n fp fn + 1 / 2 := by linarith
  rw [pq_def, pq_def, hden, div_lt_div_iff₀ hd2 hd]
  nlinarith
end Panoptic
