-- Prove2me | Theorems.hex_39.hex_5b.Thm_GlobalTheory_CompanionTheory_PoleBound_circle_zero
-- name    : GlobalTheory.CompanionTheory.PoleBound.circle_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:05:32.470156+00:00
-- url     : https://prove2.me/theorems/395b8a73-cb92-504d-bee5-d4ac5733eb95
-- title:
--   Pole Bound: circle zero
-- statement:
--   The Pole Bound construction uses the circle zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PoleReality.lean#L112-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PoleReality.lean#L112-L115

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_90.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoleReality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric
open PositivityTheory.Rg.Rsw
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PoleBound

theorem GlobalTheory.CompanionTheory.PoleBound.circle_zero (c : ℂ) (ε : ℝ) (hε : 0 < ε) (g : ℂ → ℂ) (hc : ContinuousOn g (closedBall c ε))
    (hd : DifferentiableOn ℂ g (ball c ε)) : (∮ z in C(c, ε), g z) = 0 := by sorry
