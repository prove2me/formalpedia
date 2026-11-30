-- Prove2me | Theorems.hex_09.hex_c6.Thm_Formalism_MainNotions_AuxBlock8_Pf_mem_goodReps
-- name    : Formalism.MainNotions.AuxBlock8.Pf.mem_goodReps
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:40:38.152642+00:00
-- url     : https://prove2.me/theorems/09c6e692-9307-4d7a-9fe8-0daaa83dc5a9
-- title:
--   Pf: mem good Reps
-- statement:
--   The Pf construction uses the mem good Reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/SlopeEstimateOfLemmaBSlopeLine.lean#L148-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/SlopeEstimateOfLemmaBSlopeLine.lean#L148-L151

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

theorem Formalism.MainNotions.AuxBlock8.Pf.mem_goodReps {X : Inst D L} {p : ℕ} {t0 : HH D} (h : t0 ∈ goodReps X p) : t0 ∈ reps X p ∧ Good X p t0 := by sorry
