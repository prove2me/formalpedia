-- Prove2me | solution 3 for BookProof.SirkCertificateReader.formatExample_lower_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:58:51.302181+00:00
-- url     : https://prove2.me/submissions/b68b1166-a8c8-4a3b-93ab-b4bc91f2b2b7

-- Generated from ChapterSirkCertificateReader.lean — theorem BookProof.SirkCertificateReader.formatExample_lower_pos
import Mathlib
import Definitions.hex_f8.hex_ed.Def_ChapterSirkCertificateReader
open BookProof.SirkCertificateReader









open BookProof.SirkCertifiedGap




































variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem solution : (0 : ℚ) < 1932 / 1000 := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
