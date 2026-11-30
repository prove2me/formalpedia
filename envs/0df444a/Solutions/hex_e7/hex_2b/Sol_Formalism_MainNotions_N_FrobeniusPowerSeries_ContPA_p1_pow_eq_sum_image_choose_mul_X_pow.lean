-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.p1_pow_eq_sum_image_choose_mul_X_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:05:32.8908+00:00
-- url     : https://prove2.me/submissions/d8585966-ab83-4e4f-84b1-bef0c9e47f4a

import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_da.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FormalSeriesValueAtTwoPointsGenericPoints
import Theorems.hex_8c.hex_0c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_p1_pow_eq_sum_choose_mul_X_pow_l_pow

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
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
theorem _root_.solution (hp : p1 = C (l : O) * e + u * X ^ l) (y : ℕ) :
    p1 ^ y = ∑ j ∈ (Finset.range (y + 1)).image (l * ·),
      (u ^ (j / l) * e ^ (y - j / l)) * C ((y.choose (j / l) : O) * (l : O) ^ (y - j / l)) * (X : O⟦X⟧) ^ j := by
  rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hlp.out.pos h), p1_pow_eq_sum_choose_mul_X_pow_l_pow hp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Nat.mul_div_cancel_left _ hlp.out.pos, ← pow_mul]
end Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
