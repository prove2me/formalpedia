-- Prove2me | Theorems.hex_20.hex_8b.Thm_Formalism_MainNotions_AuxBlock8_Pf_meanLoc_const_le
-- name    : Formalism.MainNotions.AuxBlock8.Pf.meanLoc_const_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:54:34.544+00:00
-- url     : https://prove2.me/theorems/208be3c9-ca5d-5473-a0c7-2ea8b492a17f
-- title:
--   Pf: mean Loc const le
-- statement:
--   The Pf construction uses the mean Loc const le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/SlopeEstimateOfLemmaBSlopeLine.lean#L183-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/SlopeEstimateOfLemmaBSlopeLine.lean#L183-L191

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Mathlib.NumberTheory.Harmonic.Bounds
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.AuxBlock8.Pf.meanLoc_const_le (K : Consts) (s : Scale) (n' : ℕ) (TT : Finset (Fin n')) (c : ℝ) (hc : 0 ≤ c) :
    meanLoc D K s n' TT (fun _ _ => c) ≤ c := by sorry
