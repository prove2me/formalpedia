-- Prove2me | Theorems.hex_18.hex_8a.Thm_Kyprianou_Ch07_upwardCreepingLevyTripletCriterionV2
-- name    : Kyprianou.Ch07.upwardCreepingLevyTripletCriterionV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T05:36:53.234488+00:00
-- url     : https://prove2.me/theorems/188a7934-5e6a-586e-ad81-6e9792c7d0f1
-- title:
--   Theorem 7.11: upward creeping, with corrected pure-jump test
-- statement:
--   Let X be a non-compound-Poisson real Lévy process with Lévy–Khintchine triplet (b, σ², Π), using the truncation x·1{|x|<1}. The first strict upward passage above level 1 has zero overshoot with positive probability if and only if one of the following holds: (i) σ²=0, ∫_{|x|<1}|x| Π(dx)<∞, and the bounded-variation drift b−∫_{|x|<1}x Π(dx) is positive; (ii) σ²>0; (iii) σ²=0, ∫_{|x|<1}|x| Π(dx)=∞, and ∫_{(0,1]} t²/B(t) Π(dt)<∞, where B(t)=∫_{[-1,0)} (−z) min(−z,t) Π(dz). Interpret the latter integral in the extended nonnegative sense; at a positive t with B(t)=0 the quotient is infinite.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.11; pure-jump criterion corrected according to Doney (2007), Fluctuation Theory for Lévy Processes, §6.4, Theorem 20.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch07

/-- Theorem 7.11, complete three-case upward creeping criterion. -/
theorem upwardCreepingLevyTripletCriterionV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi) :
    let finiteVariationJumpMass : Prop :=
      (∫⁻ x : Real in {x | |x| < 1},
        ENNReal.ofReal |x| ∂Pi) < ⊤
    let canonicalDrift : Real :=
      b - ∫ x : Real in {x | |x| < 1}, x ∂Pi
    let unboundedPureJump : Prop :=
      sigma2 = 0 ∧ ¬ finiteVariationJumpMass
    let mixedJumpCriterion : Prop :=
      (∫⁻ t : Real in Set.Ioc 0 1,
         ENNReal.ofReal (t^2) /
         (∫⁻ z : Real in Set.Ico (-1) 0,
            ENNReal.ofReal ((-z) * min (-z) t) ∂Pi) ∂Pi) < ⊤
    (0 < Kyprianou.Ch05.creepingProbability
        P X (fun _ => (⊤ : WithTop NNReal)) 1 ↔
      ((sigma2 = 0 ∧ finiteVariationJumpMass ∧ 0 < canonicalDrift) ∨
       (0 < sigma2) ∨
       (unboundedPureJump ∧ mixedJumpCriterion))) := by
  sorry

end Kyprianou.Ch07
