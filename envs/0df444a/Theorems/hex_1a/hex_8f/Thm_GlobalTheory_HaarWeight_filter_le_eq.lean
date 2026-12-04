-- Prove2me | Theorems.hex_1a.hex_8f.Thm_GlobalTheory_HaarWeight_filter_le_eq
-- name    : GlobalTheory.HaarWeight.filter_le_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:15:16.380561+00:00
-- url     : https://prove2.me/theorems/1a8f83fc-8f30-5fff-966d-fae2ab73a340
-- title:
--   Haar Weight: filter le eq
-- statement:
--   The Haar Weight construction uses the filter le eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramInvariantPowLeHaarWeight.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramInvariantPowLeHaarWeight.lean#L14-L18

import Mathlib
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_41.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramInvariantPowLeHaarWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Finset
open GlobalTheory GlobalTheory.HaarWeight

theorem GlobalTheory.HaarWeight.filter_le_eq {p : ℕ} (a : Fin p) :
    (univ.filter fun b : Fin p => b ≤ a) = univ.filter fun b : Fin p => b.1 < a.1 + 1 := by sorry
