-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.formalSeriesValueAtTwoPoints_genericPoints
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:13:48.27059+00:00
-- url     : https://prove2.me/submissions/ee0dda9b-157e-4a15-8a4b-6c3c652710cc

import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_da.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FormalSeriesValueAtTwoPointsGenericPoints
import Theorems.hex_41.hex_41.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_dist_X_pow
import Theorems.hex_8c.hex_0c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_p1_pow_eq_sum_choose_mul_X_pow_l_pow
import Theorems.hex_df.hex_2c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_addVal_coef
import Theorems.hex_7d.hex_8b.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_coef_ne_zero
import Theorems.hex_34.hex_b0.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Mprime_cont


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
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
theorem _root_.solution (hl : (l : O) ∈ IsLocalRing.maximalIdeal O) (hl0 : (l : O) ≠ 0) (he : IsUnit e)
    (hu : IsUnit u) (hp : p1 = C (l : O) * e + u * X ^ l) (y be : ℕ) (hbe : 1 ≤ be) :
    cont ϖ ((X : O⟦X⟧) ^ (l * be)) (p1 ^ y) =
      ⨅ i ∈ Finset.range (min y (be - 1) + 1),
        (((IsDiscreteValuationRing.addVal O (l : O)).toNat * (y - i + padicValNat l (y.choose i)) : ℕ) : ℕ∞) := by
  obtain ⟨hX, hD⟩ := dist_X_pow (O := O) l
  have hD' : 1 ≤ wdeg ((X : O⟦X⟧) ^ l) := by rw [hD]; exact hlp.out.one_lt.le
  have key := Mprime_cont hϖ hX hD' (Finset.range (y + 1))
    (fun i => u ^ i * e ^ (y - i))
    (fun i _ => (hu.pow _).mul (he.pow _))
    (fun i => (y.choose i : O) * (l : O) ^ (y - i))
    (fun i hi => coef_ne_zero hl hl0 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) be
  rw [pow_mul, p1_pow_eq_sum_choose_mul_X_pow_l_pow hp y, key]
  have hset : (Finset.range (y + 1)).filter (· < be) = Finset.range (min y (be - 1) + 1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hset]
  refine iInf_congr (fun i => iInf_congr (fun hi => ?_))
  have hi' : i ≤ y := by simp only [Finset.mem_range] at hi; omega
  exact addVal_coef hl hl0 hi'
end Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
