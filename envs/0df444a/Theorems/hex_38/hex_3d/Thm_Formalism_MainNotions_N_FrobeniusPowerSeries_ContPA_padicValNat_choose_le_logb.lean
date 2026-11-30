-- Prove2me | Theorems.hex_38.hex_3d.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_padicValNat_choose_le_logb
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.padicValNat_choose_le_logb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:51:43.097831+00:00
-- url     : https://prove2.me/theorems/383de505-ef4e-4080-a799-d18ba3d1940d
-- title:
--   Cont PA: padic Val Nat choose le logb
-- statement:
--   The Cont PA construction uses the padic Val Nat choose le logb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/FormalSeriesValueAtTwoPointsGenericPoints.lean#L290-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/FormalSeriesValueAtTwoPointsGenericPoints.lean#L290-L295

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
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [hlp : Fact l.Prime] {p1 e u : O⟦X⟧}
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
omit hϖ

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.padicValNat_choose_le_logb (n i : ℕ) : (padicValNat l (n.choose i) : ℝ) ≤ Real.logb l n := by sorry
