-- Prove2me | Theorems.hex_12.hex_72.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_mem_of_mem_span_pair
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.mem_of_mem_span_pair
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:59:54.326798+00:00
-- url     : https://prove2.me/theorems/1272280e-d599-4e9a-9f6a-af43c6e38f6e
-- title:
--   Cont PA: mem of mem span pair
-- statement:
--   The Cont PA construction uses the mem of mem span pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/FormalSeriesValueAtTwoPointsGenericPoints.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/FormalSeriesValueAtTwoPointsGenericPoints.lean#L11-L13

import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_da.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FormalSeriesValueAtTwoPointsGenericPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
open Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.mem_of_mem_span_pair {R : Type*} [CommRing R] {a b z : R} {J : Ideal R}
    (hz : z ∈ Ideal.span {a, b}) (ha : a ∈ J) (hb : b ∈ J) : z ∈ J := by sorry
