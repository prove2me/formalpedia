-- Prove2me | Theorems.hex_0f.hex_94.Thm_GlobalTheory_CompanionTheory_MajC_measurable_det_of_M22
-- name    : GlobalTheory.CompanionTheory.MajC.measurable_det_of_M22
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:30:41.755639+00:00
-- url     : https://prove2.me/theorems/0f94065d-16ac-5a80-aa27-22b001dbe32c
-- title:
--   Maj C: measurable det of M22
-- statement:
--   The Maj C construction uses the measurable det of M22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableDetInvMulMajorant.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableDetInvMulMajorant.lean#L12-L21

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_3a.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDetInvMulMajorant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC

theorem GlobalTheory.CompanionTheory.MajC.measurable_det_of_M22 : Measurable (fun h : M22 => (Matrix.of h).det) := by sorry
