-- Prove2me | solution 3 for BookProof.SpinStatistics.fermiCreate1_eq_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:29:55.086998+00:00
-- url     : https://prove2.me/submissions/19c2e816-f2f1-410e-983d-c5ce2c57f9b8

-- Generated from ChapterSpinStatistics.lean — theorem BookProof.SpinStatistics.fermiCreate1_eq_conjTranspose
import Mathlib
import Definitions.hex_d1.hex_e0.Def_ChapterSpinStatistics
open BookProof.SpinStatistics



open Matrix
theorem solution : fermiCreate1 = fermiAnnih1ᴴ := by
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
  | (try unfold fermiCreate1; first | rfl | ring | abel | norm_num | simp_all | grind)
