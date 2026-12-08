-- Prove2me | solution 3 for BookProof.SpinStatistics.fermiCreate2_eq_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:29:55.045669+00:00
-- url     : https://prove2.me/submissions/ec0bb744-33c4-4ed6-8eea-1bcf88daf778

-- Generated from ChapterSpinStatistics.lean — theorem BookProof.SpinStatistics.fermiCreate2_eq_conjTranspose
import Mathlib
import Definitions.hex_d1.hex_e0.Def_ChapterSpinStatistics
open BookProof.SpinStatistics



open Matrix
theorem solution : fermiCreate2 = fermiAnnih2ᴴ := by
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
  | (try unfold fermiCreate2; first | rfl | ring | abel | norm_num | simp_all | grind)
