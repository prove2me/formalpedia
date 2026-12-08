-- Prove2me | solution 2 for BookProof.ChapterShannonSampling.half_add_period
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:56.758973+00:00
-- url     : https://prove2.me/submissions/eadae68f-f162-4551-b1d9-df255a3b155e

-- Generated from ChapterShannonSampling.lean — theorem BookProof.ChapterShannonSampling.half_add_period
import Mathlib
import Definitions.hex_f6.hex_65.Def_ChapterShannonSampling
open BookProof.ChapterShannonSampling



open MeasureTheory Complex AddCircle intervalIntegral Set
open scoped Real ComplexConjugate

variable {T : ℝ} [hT : Fact (0 < T)]

omit hT in
theorem solution : -(T / 2) + T = T / 2 := by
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
