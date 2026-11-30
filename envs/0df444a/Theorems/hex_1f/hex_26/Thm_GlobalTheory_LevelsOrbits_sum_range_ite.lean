-- Prove2me | Theorems.hex_1f.hex_26.Thm_GlobalTheory_LevelsOrbits_sum_range_ite
-- name    : GlobalTheory.LevelsOrbits.sum_range_ite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:41:59.121702+00:00
-- url     : https://prove2.me/theorems/1f26b547-610f-48ec-9c95-89121f0442f0
-- title:
--   Levels Orbits: sum range ite
-- statement:
--   The Levels Orbits construction uses the sum range ite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/LevelsUsedBalancedValueOrbitSums.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/LevelsUsedBalancedValueOrbitSums.lean#L51-L56

import Mathlib
import Definitions.hex_53.hex_8d.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationChoiceHypothesis
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_5a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CyclicSolvable
import Definitions.hex_ae.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSums
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.L2.DIV Formalism.BasicNotions Formalism.UnitaryBoundIntegral
open GlobalTheory GlobalTheory.LevelsOrbits

theorem GlobalTheory.LevelsOrbits.sum_range_ite (d : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range d, (if Odd i ∧ i < d then f i else 0) = ∑ i ∈ Formalism.IncomingBounds.oddLevels d, f i := by sorry
