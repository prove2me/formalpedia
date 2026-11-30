-- Prove2me | Theorems.hex_18.hex_9d.Thm_GlobalTheory_LevelsOrbits_FOrb_step
-- name    : GlobalTheory.LevelsOrbits.FOrb_step
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:31:44.689176+00:00
-- url     : https://prove2.me/theorems/189d242c-3d7d-500f-bb64-0ae4a59d5e25
-- title:
--   Levels Orbits: FOrb step
-- statement:
--   The Levels Orbits construction uses the FOrb step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/LevelsUsedBalancedValueOrbitSums.lean#L169-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/LevelsUsedBalancedValueOrbitSums.lean#L169-L175

import Mathlib
import Definitions.hex_53.hex_8d.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationChoiceHypothesis
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_5a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CyclicSolvable
import Definitions.hex_ae.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSums
import Theorems.hex_ed.hex_97.Thm_Formalism_BasicNotions_FOrb_step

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

theorem GlobalTheory.LevelsOrbits.FOrb_step (N : NumDatum) (j l : ℕ) (z : RPl N.R) (c : ZMod (N.ordP l)) :
    N.FOrb j l (N.pos l z c.val) = N.FOrb j l z := by sorry
