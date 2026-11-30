-- Prove2me | Theorems.hex_22.hex_cb.Thm_GlobalTheory_CompanionTheory_EisTube_continuous_ker_right
-- name    : GlobalTheory.CompanionTheory.EisTube.continuous_ker_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T11:36:27.812454+00:00
-- url     : https://prove2.me/theorems/22cb8436-ddbd-4ee4-978a-b2eb9c1cb68e
-- title:
--   Eis Tube: continuous ker right
-- statement:
--   The Eis Tube construction uses the continuous ker right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableExpNegSumAbs.lean#L88-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableExpNegSumAbs.lean#L88-L90

import Mathlib
import Definitions.hex_5a.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableExpNegSumAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
universe u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisTube

theorem GlobalTheory.CompanionTheory.EisTube.continuous_ker_right {ι : Type} [Fintype ι] (z : ι → ℂ) : Continuous (ker z) := by sorry
