-- Prove2me | solution 2 for BookProof.SirkCertificateReader.parseDec_neg_example
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:50.422531+00:00
-- url     : https://prove2.me/submissions/ec9781cb-48e6-4736-a408-2af919f7484e

-- Generated from ChapterSirkCertificateReader.lean — theorem BookProof.SirkCertificateReader.parseDec_neg_example
import Mathlib
import Definitions.hex_f8.hex_ed.Def_ChapterSirkCertificateReader
open BookProof.SirkCertificateReader









open BookProof.SirkCertifiedGap
theorem solution : parseDec "-0.4231".toList = some ⟨-4231, 4⟩ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
