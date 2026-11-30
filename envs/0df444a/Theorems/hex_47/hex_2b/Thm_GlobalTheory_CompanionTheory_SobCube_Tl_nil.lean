-- Prove2me | Theorems.hex_47.hex_2b.Thm_GlobalTheory_CompanionTheory_SobCube_Tl_nil
-- name    : GlobalTheory.CompanionTheory.SobCube.Tl_nil
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:19:33.044197+00:00
-- url     : https://prove2.me/theorems/472b11a2-e186-5912-a9d4-22eaa769b64a
-- title:
--   Sob Cube: Tl nil
-- statement:
--   The Sob Cube construction uses the Tl nil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PoincareValueBoundOnCube.lean#L100-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PoincareValueBoundOnCube.lean#L100-L100

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_e2.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoincareValueBoundOnCube
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ENNReal
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobCube

theorem GlobalTheory.CompanionTheory.SobCube.Tl_nil {ι : Type} [DecidableEq ι] : Tl ([] : List ι) = {[]} := by sorry
