-- Prove2me | solution 2 for PHIP1886.incremento_A
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:19:17.486367+00:00
-- url     : https://prove2.me/submissions/5c791795-a517-45e2-9986-9fa6873d7d11

import Mathlib
import Definitions.hex_73.hex_49.Def_RHPF28_PHIP1886_559e0c85eff3
open MeasureTheory Set
open PHIP1886
theorem solution (Θ W a c : Int) :
    (4 * (Θ + a) - (W + a * c) ^ 2) - (4 * Θ - W ^ 2) = 4 * a - 2 * W * a * c - a ^ 2 * c ^ 2 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
