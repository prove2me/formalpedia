-- Prove2me | Theorems.hex_42.hex_fa.Thm_CompanionTheory_WaveGrid_free_dist
-- name    : CompanionTheory.WaveGrid.free_dist
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:33:57.704379+00:00
-- url     : https://prove2.me/theorems/42fa1071-3f04-5434-a2ec-f2d7a0579028
-- title:
--   Wave Grid: free dist
-- statement:
--   The Wave Grid construction uses the free dist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/Bridge.lean#L30-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/Bridge.lean#L30-L51

import Definitions.hex_bc.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OnePointBasisFundamentalDomainVolume
import Definitions.hex_58.hex_a1.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_InterlacingGrids_FreeFamily
import Definitions.hex_58.hex_15.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_InterlacingGrids_LagSum
import Definitions.hex_af.hex_e1.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_InterlacingGrids_GridSum
import Definitions.hex_ff.hex_9d.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Finset

theorem CompanionTheory.WaveGrid.free_dist {Y : Finset ℝ} (hsep : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → 5 ≤ |y - y'|) {y : ℝ} (hy : y ∈ Y)
    {l : C.Letter} (hl : ∃ y' ∈ Y, y' ≠ y ∧ (l = (true, y') ∨ l = (false, y' + 1))) :
    2 < |y - l.2| ∧ 2 < |(y + 1) - l.2| := by sorry
