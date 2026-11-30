-- Prove2me | Theorems.hex_41.hex_09.Thm_PositivityTheory_SiegelWeilFormula_Act_latHaar
-- name    : PositivityTheory.SiegelWeilFormula.Act.latHaar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T09:03:39.504227+00:00
-- url     : https://prove2.me/theorems/4109ed36-bd50-523b-ba66-425b161d2168
-- title:
--   Act: lat Haar
-- statement:
--   The Act construction uses the lat Haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/IsFirstChernFamily.lean#L15-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/IsFirstChernFamily.lean#L15-L49

import Mathlib
import Definitions.hex_4f.hex_e2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_IsFirstChernFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act

theorem PositivityTheory.SiegelWeilFormula.Act.latHaar : LatHaar := by sorry
