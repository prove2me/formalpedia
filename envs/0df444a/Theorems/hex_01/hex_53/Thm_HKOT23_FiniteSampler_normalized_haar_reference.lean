-- Prove2me | Theorems.hex_01.hex_53.Thm_HKOT23_FiniteSampler_normalized_haar_reference
-- name    : HKOT23.FiniteSampler.normalized_haar_reference
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:54:05.176803+00:00
-- url     : https://prove2.me/theorems/0153f997-47f8-589a-b27d-96ffefe2dfdf
-- title:
--   Normalized Haar law for the HKOT ensemble
-- statement:
--   Construct a Haar reference with normalized mass and left invariance in the measurable-space convention of the HKOT moment definitions.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference

set_option autoImplicit false
set_option linter.all false

open MeasureTheory QAlgorithms.Schur HKOT23

theorem HKOT23.FiniteSampler.normalized_haar_reference (d : ℕ) :
    ∃ H : IncoherentPurity.Adaptive.HaarBasis d,
      haarReferenceLaw H = unitaryHaar d ∧
      IsProbabilityMeasure (haarReferenceLaw H) ∧
      Measure.IsMulLeftInvariant (haarReferenceLaw H) := by sorry
