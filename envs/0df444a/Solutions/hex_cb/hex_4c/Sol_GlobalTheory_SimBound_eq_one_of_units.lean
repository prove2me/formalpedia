-- Prove2me | solution 1 for GlobalTheory.SimBound.eq_one_of_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:40:30.786499+00:00
-- url     : https://prove2.me/submissions/25abbbb4-9e79-4438-9ad8-0de822d140cd

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_af.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeFactorFormGroupBoundedOfTestSupport
import Theorems.hex_06.hex_c6.Thm_GlobalTheory_SimBound_eq_one_of_forall_prime
import Theorems.hex_f0.hex_72.Thm_GlobalTheory_SimBound_not_dvd_of_padicNorm
import Theorems.hex_54.hex_a2.Thm_GlobalTheory_SimBound_not_dvd_of_valuation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open GlobalTheory GlobalTheory.SimBound
namespace GlobalTheory.SimBound
theorem _root_.solution (p : ℕ) [Fact p.Prime] {r : ℚ} (hr : 0 < r)
    (hw : ∀ w : AwayP p, Valued.v (algebraMap ℚ (w.1.adicCompletion ℚ) r) = 1) (hp : padicNorm p r = 1) :
    r = 1 := by
  refine eq_one_of_forall_prime hr fun q hq => ?_
  by_cases hqp : q = p
  · subst hqp; exact not_dvd_of_padicNorm q hp
  · refine not_dvd_of_valuation hq (placeOf p hq hqp).1 rfl ?_
    rw [← valuedAdicCompletion_eq_valuation']
    exact hw (placeOf p hq hqp)
end GlobalTheory.SimBound
