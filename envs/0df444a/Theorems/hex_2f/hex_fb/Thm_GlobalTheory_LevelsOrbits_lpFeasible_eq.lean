-- Prove2me | Theorems.hex_2f.hex_fb.Thm_GlobalTheory_LevelsOrbits_lpFeasible_eq
-- name    : GlobalTheory.LevelsOrbits.lpFeasible_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:50:31.29489+00:00
-- url     : https://prove2.me/theorems/2ffb9900-c1a9-55f2-a39d-c6b9f9a6d83c
-- title:
--   Levels Orbits: lp Feasible eq
-- statement:
--   The Levels Orbits construction uses the lp Feasible eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/LevelsUsedBalancedValueOrbitSums.lean#L67-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/LevelsUsedBalancedValueOrbitSums.lean#L67-L97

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

theorem GlobalTheory.LevelsOrbits.lpFeasible_eq (l d : ℕ) [NeZero d] (D : ZMod d → ℝ) :
    lpFeasible l d D = {t : ℝ | ∃ x, Formalism.IncomingBounds.IsFlow l d D x ∧ Formalism.IncomingBounds.flowVal d x = t} := by sorry
