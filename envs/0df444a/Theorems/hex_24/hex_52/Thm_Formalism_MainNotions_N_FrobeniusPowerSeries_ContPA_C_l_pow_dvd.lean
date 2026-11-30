-- Prove2me | Theorems.hex_24.hex_52.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_C_l_pow_dvd
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.C_l_pow_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:33:38.518385+00:00
-- url     : https://prove2.me/theorems/2452be63-2909-4494-b888-99f5f70c4453
-- title:
--   Cont PA: C l pow dvd
-- statement:
--   The Cont PA construction uses the C l pow dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/FormalSeriesValueAtTwoPointsGenericPoints.lean#L102-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/FormalSeriesValueAtTwoPointsGenericPoints.lean#L102-L111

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.C_l_pow_dvd {ϖ : O} (hϖ : Irreducible ϖ) {l : ℕ} (hl0 : (l : O) ≠ 0) {n k : ℕ}
    (hk : k ≤ (IsDiscreteValuationRing.addVal O (l : O)).toNat * n) :
    (C ϖ : O⟦X⟧) ^ k ∣ (C (l : O) : O⟦X⟧) ^ n := by sorry
