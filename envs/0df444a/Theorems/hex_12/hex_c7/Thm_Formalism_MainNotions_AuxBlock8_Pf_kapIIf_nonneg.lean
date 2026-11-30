-- Prove2me | Theorems.hex_12.hex_c7.Thm_Formalism_MainNotions_AuxBlock8_Pf_kapIIf_nonneg
-- name    : Formalism.MainNotions.AuxBlock8.Pf.kapIIf_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:09:03.043153+00:00
-- url     : https://prove2.me/theorems/12c71d3a-339e-5a0d-8669-e4eac72d3fde
-- title:
--   Pf: kap IIf nonneg
-- statement:
--   The Pf construction uses the kap IIf nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/SlopeEstimateOfLemmaBSlopeLine.lean#L193-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/SlopeEstimateOfLemmaBSlopeLine.lean#L193-L197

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

theorem Formalism.MainNotions.AuxBlock8.Pf.kapIIf_nonneg (K : Consts) (hK : K.Nonneg) (L : SizeData₂ D) (N : ℕ) : 0 ≤ kapIIf K L N := by sorry
