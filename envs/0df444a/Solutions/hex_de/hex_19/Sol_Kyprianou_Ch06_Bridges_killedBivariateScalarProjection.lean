-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.killedBivariateScalarProjection
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:21:24.60141+00:00
-- url     : https://prove2.me/submissions/992ebc72-6861-4333-9c3e-3647542c219d

import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
import Theorems.hex_97.hex_d5.Thm_Kyprianou_Ch06_Bridges_bivariateProjectionSubordinator
import Theorems.hex_ea.hex_6a.Thm_Kyprianou_Ch06_Bridges_subordinatorToPublished
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- An independently killed bivariate ladder process yields an independently
killed scalar subordinator under an additive monotone continuous projection. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : NNReal → Ω → NNReal × NNReal)
    (hS : Kyprianou.Ch06.IsBivariateSubordinator P S)
    (p : NNReal × NNReal → ℝ) (hp : Continuous p) (hm : Monotone p)
    (hz : p (0,0) = 0)
    (hd : ∀ a b : NNReal × NNReal, b ≤ a → p (a-b) = p a-p b)
    (T : Ω → NNReal) (hT : Measurable T) (q : ℝ) (hq : 0 < q)
    (hsurv : ∀ t : NNReal, P {w | t < T w} =
      ENNReal.ofReal (Real.exp (-q * (t : ℝ))))
    (hind : IndepFun T (fun w t => S t w) P) :
    Kyprianou.Ch05.IsKilledSubordinator P
      (fun t w => if t = 0 then 0 else p (S t w))
      (fun w => (T w : WithTop NNReal)) q := by
  have hsub := Kyprianou.Ch06.Bridges.bivariateProjectionSubordinator P S hS p hp hm hz hd
  refine ⟨Kyprianou.Ch06.Bridges.subordinatorToPublished P _ hsub, hq.le,
    WithTop.measurable_coe.comp hT, fun he => (hq.ne' he).elim, ?_, ?_⟩
  · intro t
    simpa only [WithTop.coe_lt_coe] using hsurv t
  · let f : (NNReal → NNReal × NNReal) → (NNReal → ℝ) :=
      fun x t => if t = 0 then 0 else p (x t)
    have hf : Measurable f := by
      apply measurable_pi_lambda
      intro t
      by_cases ht : t = 0
      · simp [f, ht, measurable_const]
      · simpa [f, ht, Function.comp_def] using hp.measurable.comp (measurable_pi_apply t)
    exact hind.comp WithTop.measurable_coe hf
