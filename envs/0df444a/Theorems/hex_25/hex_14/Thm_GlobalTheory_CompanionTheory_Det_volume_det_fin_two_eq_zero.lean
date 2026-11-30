-- Prove2me | Theorems.hex_25.hex_14.Thm_GlobalTheory_CompanionTheory_Det_volume_det_fin_two_eq_zero
-- name    : GlobalTheory.CompanionTheory.Det.volume_det_fin_two_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:51:24.791175+00:00
-- url     : https://prove2.me/theorems/25144ffc-d42a-4a5c-aadb-58560ec78914
-- title:
--   Det: volume det fin two eq zero
-- statement:
--   The Det construction uses the volume det fin two eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VolumeSingularMatricesEqZero.lean#L6-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VolumeSingularMatricesEqZero.lean#L6-L45

import Mathlib
import Definitions.hex_6b.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VolumeSingularMatricesEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Det

theorem GlobalTheory.CompanionTheory.Det.volume_det_fin_two_eq_zero :
    MeasureTheory.volume {h : Fin 2 → Fin 2 → ℝ | (Matrix.of h).det = 0} = 0 := by sorry
