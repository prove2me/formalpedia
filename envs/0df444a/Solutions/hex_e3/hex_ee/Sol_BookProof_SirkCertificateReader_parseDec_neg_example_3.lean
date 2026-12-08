-- Prove2me | solution 3 for BookProof.SirkCertificateReader.parseDec_neg_example
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:45:17.827736+00:00
-- url     : https://prove2.me/submissions/740cc046-c847-4e4e-b0d6-86747a3a48d3

-- Generated from ChapterSirkCertificateReader.lean — theorem BookProof.SirkCertificateReader.parseDec_neg_example
import Mathlib
import Definitions.hex_f8.hex_ed.Def_ChapterSirkCertificateReader
open BookProof.SirkCertificateReader









open BookProof.SirkCertifiedGap
theorem solution : parseDec "-0.4231".toList = some ⟨-4231, 4⟩ := by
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
  | (try unfold parseDec; try unfold toList; try unfold some; first | rfl | ring | abel | norm_num | simp_all | grind)
