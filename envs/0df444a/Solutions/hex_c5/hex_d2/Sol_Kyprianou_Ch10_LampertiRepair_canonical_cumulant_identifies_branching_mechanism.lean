-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.canonical_cumulant_identifies_branching_mechanism
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T19:19:30.226173+00:00
-- url     : https://prove2.me/submissions/49b32751-07e5-4cd3-9267-d0754c969e5c

import Theorems.hex_e4.hex_24.Thm_Kyprianou_Ch10_LampertiRepair_zero_cumulant_derivative_from_integral_equation
import Theorems.hex_bf.hex_a5.Thm_Kyprianou_Ch10_LampertiRepair_extend_positive_cumulant_integral_equation_to_zero
import Theorems.hex_fd.hex_88.Thm_Kyprianou_Ch10_LampertiRepair_canonical_affine_cumulant_from_characteristics
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hψ : Continuous (fun z : ℝ => Mechanism.psi T z.toNNReal))
    (F : Time → Time → Time → ℝ)
    (hF : ∀ x t : Time, Continuous (F x t) ∧ Antitone (F x t) ∧ ∀ q, F x t q ∈ Icc 0 1)
    (hMeas : ∀ q : Time, Measurable (fun t : ℝ => F 1 (Real.toNNReal t) q))
    (hZero : ∀ t q, F 0 t q = 1)
    (hLap : ∀ x t q : Time, laplace Y x t q = ENNReal.ofReal (F x t q))
    (hFlow : ∀ q H : ℝ, 0 < q → 0 ≤ H →
      ∃ y : ℝ → ℝ, y 0 = q ∧ ∀ t ∈ Icc 0 H, 0 < y t ∧
        HasDerivWithinAt y (-(Mechanism.psi T (Real.toNNReal (y t)))) (Icc 0 H) t)
    (hChar : ∀ (x : Time), 0 < x → ∀ (q t H : ℝ), 0 < q → 0 ≤ t → t < H →
      ∀ y : ℝ → ℝ, y 0 = q →
      (∀ s ∈ Icc 0 H, 0 < y s ∧ HasDerivWithinAt y
        (-(Mechanism.psi T (Real.toNNReal (y s)))) (Icc 0 H) s) →
      F x (Real.toNNReal t) (Real.toNNReal q) = Real.exp (-(y t*(x : ℝ)))) :
    HasIdentifiedMechanism Y T := by
  let ψ (z : ℝ) := Mechanism.psi T z.toNNReal
  let U (t : ℝ) (q : Time) := -Real.log (F 1 (Real.toNNReal t) q)
  obtain ⟨hU,hAff,hD⟩ := Kyprianou.Ch10.LampertiRepair.canonical_affine_cumulant_from_characteristics F ψ hF hZero hFlow hChar
  change (∀ t : ℝ, Continuous (U t) ∧ Monotone (U t) ∧ ∀ q, 0 ≤ U t q) at hU
  change (∀ x t q : Time, F x t q = Real.exp (-(U (t : ℝ) q*(x : ℝ)))) at hAff
  change (∀ q : Time, 0 < q → U 0 q = (q : ℝ) ∧
      ∀ t ≥ 0, HasDerivWithinAt (fun s => U s q) (-(ψ (U t q))) (Ici 0) t) at hD
  have hm (q : Time) : Measurable (fun t => U t q) := ((hMeas q).log).neg
  have hI0 := Kyprianou.Ch10.LampertiRepair.extend_positive_cumulant_integral_equation_to_zero U ψ hψ hU hm hD
  have hC1 : ContinuousOn (fun t => U t 1) (Ici 0) :=
    fun t ht => ((hD 1 zero_lt_one).2 t ht).continuousWithinAt
  have hD0 := Kyprianou.Ch10.LampertiRepair.zero_cumulant_derivative_from_integral_equation U ψ hψ (fun t => (hU t).2) (hm 0) hC1 hI0
  refine ⟨U,⟨?_,?_⟩,?_⟩
  · intro q
    by_cases hq : 0 < q
    · exact (hD q hq).1
    have H : q = 0 := le_antisymm (le_of_not_gt hq) zero_le
    simpa [H] using hD0.1
  · intro t ht q
    refine ⟨(hU t).2.2 q,?_⟩
    by_cases hq : 0 < q
    · exact (hD q hq).2 t ht
    have H : q = 0 := le_antisymm (le_of_not_gt hq) zero_le
    subst q
    exact hD0.2 t ht
  · intro x t q
    rw [hLap,hAff]
    simp only [expNegMass,ENNReal.coe_ne_top,if_false,ENNReal.coe_toReal,
      Real.coe_toNNReal _ ((hU _).2.2 q)]
