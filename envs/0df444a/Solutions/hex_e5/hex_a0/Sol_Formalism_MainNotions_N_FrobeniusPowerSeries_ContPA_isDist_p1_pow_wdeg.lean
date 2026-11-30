-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.isDist_p1_pow_wdeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:01:55.438463+00:00
-- url     : https://prove2.me/submissions/662dad7f-f3bc-4d7b-82a0-d9dd872a93f4

import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_da.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FormalSeriesValueAtTwoPointsGenericPoints
import Theorems.hex_16.hex_2b.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_dist_of_map_eq
import Theorems.hex_79.hex_ca.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_residue_map_p1_eq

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
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
theorem _root_.solution (hl : (l : O) ∈ IsLocalRing.maximalIdeal O) (hu : IsUnit u)
    (hp : p1 = C (l : O) * e + u * X ^ l) (y : ℕ) :
    IsDist (p1 ^ y) ∧ wdeg (p1 ^ y) = l * y := dist_of_map_eq ((hu.map (PowerSeries.map (IsLocalRing.residue O))).pow y) (l * y)
    (by rw [map_pow, residue_map_p1_eq hl hp, mul_pow, ← pow_mul])
end Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
