-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.X_pow_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:56:23.112205+00:00
-- url     : https://prove2.me/submissions/3dce3a9f-aee4-4384-bd74-68f2ed179bc6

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
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
theorem _root_.solution (hu : IsUnit u) (hp : p1 = C (l : O) * e + u * X ^ l) (a : ℕ) :
    (X : O⟦X⟧) ^ (l * a) = ∑ i ∈ Finset.range (a + 1),
      ((↑(hu.unit⁻¹) : O⟦X⟧) ^ a * (-e) ^ (a - i)) * C ((a.choose i : O) * (l : O) ^ (a - i)) * p1 ^ i := by
  have hinv : (↑(hu.unit⁻¹) : O⟦X⟧) * u = 1 := hu.unit.inv_mul
  have hX : (X : O⟦X⟧) ^ l = ↑(hu.unit⁻¹) * (p1 + -(C (l : O) * e)) := by
    rw [hp]
    linear_combination (-(X ^ l : O⟦X⟧)) * hinv
  rw [pow_mul, hX, mul_pow, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow, map_natCast]
  ring
end Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
