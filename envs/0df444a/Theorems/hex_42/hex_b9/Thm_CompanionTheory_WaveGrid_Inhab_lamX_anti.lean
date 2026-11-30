-- Prove2me | Theorems.hex_42.hex_b9.Thm_CompanionTheory_WaveGrid_Inhab_lamX_anti
-- name    : CompanionTheory.WaveGrid.Inhab.lamX_anti
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T07:08:13.400468+00:00
-- url     : https://prove2.me/theorems/42b9fd70-3dbf-4c93-ab6e-cb1e0b9e197f
-- title:
--   Inhab: lam X anti
-- statement:
--   The Inhab construction uses the lam X anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/NqOfLamData.lean#L156-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/NqOfLamData.lean#L156-L160

import Definitions.hex_7f.hex_93.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_PStarTie
import Definitions.hex_fd.hex_42.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_CfgTie
import Definitions.hex_d8.hex_5b.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_NqOfLamData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.Inhab
open Formalism.FourierDecayAlt Finset CompanionTheory.WaveGrid GroundTheory.BlockD.FourierDecayAlt.WaveGridLiftGrid

theorem CompanionTheory.WaveGrid.Inhab.lamX_anti (x : ℤ) (hx : 0 ≤ x) : StrictAnti (lamX x) := by sorry
