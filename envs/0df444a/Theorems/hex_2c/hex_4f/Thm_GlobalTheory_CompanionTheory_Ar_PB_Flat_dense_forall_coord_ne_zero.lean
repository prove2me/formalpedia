-- Prove2me | Theorems.hex_2c.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_PB_Flat_dense_forall_coord_ne_zero
-- name    : GlobalTheory.CompanionTheory.Ar.PB.Flat.dense_forall_coord_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:10:43.439044+00:00
-- url     : https://prove2.me/theorems/2c4f5602-3a3c-43f9-8b7f-f423d5d0b560
-- title:
--   Flat: dense forall coord ne zero
-- statement:
--   The Flat construction uses the dense forall coord ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/DenseCoordinateTorus.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/DenseCoordinateTorus.lean#L7-L13

import Definitions.hex_97.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntegralAngMeas
import Definitions.hex_fc.hex_26.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DenseCoordinateTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar.PB.Flat
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Flat

theorem GlobalTheory.CompanionTheory.Ar.PB.Flat.dense_forall_coord_ne_zero : ∀ n : ℕ, Dense {z : Fin n → ℂ | ∀ i, z i ≠ 0} := by sorry
