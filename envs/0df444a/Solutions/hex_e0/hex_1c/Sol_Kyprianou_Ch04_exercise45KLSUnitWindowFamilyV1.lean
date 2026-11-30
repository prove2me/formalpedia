-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45KLSUnitWindowFamilyV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:38:25.912086+00:00
-- url     : https://prove2.me/submissions/58cda5ae-66be-4ff3-a0d4-8b50cb788405

import Mathlib
import Definitions.hex_32.hex_aa.Def_Kyprianou_Ch04_Exercise4_5CertificationV3
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Theorems.hex_10.hex_61.Thm_Kyprianou_Ch04_exercise45PRMUnitWindowV1
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- All countably many closed-cutoff Poisson windows admit simple unit atoms. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (N : PoissonRandomMeasure.{0,0,0} P ν) (e : ℕ → ℝ)
    (he : ∀ n, 0 < e n) (H : ℕ) :
    ∀ᵐ w ∂P, ∃ F : ℕ → Finset (ℝ × ℝ), ∀ n,
      (N.N w).restrict (Ioc (0:ℝ) (H:ℝ) ×ˢ {x : ℝ | e n ≤ |x|}) =
        ∑ p ∈ F n, Measure.dirac p ∧
      (∀ p, p ∈ F n ↔
        p ∈ Ioc (0:ℝ) (H:ℝ) ×ˢ {x : ℝ | e n ≤ |x|} ∧ N.N w {p} = 1) ∧
      (∀ p ∈ F n, ∀ q ∈ F n, p.1 = q.1 → p = q) := by
  have h (n : ℕ) := Kyprianou.Ch04.exercise45PRMUnitWindowV1 P ν N
    {x : ℝ | e n ≤ |x|} (measurableSet_le measurable_const measurable_id.abs)
    (hν.measure_setOf_abs_ge_lt_top (he n)) H
  filter_upwards [ae_all_iff.mpr h] with w hw
  choose F hF using hw
  exact ⟨F,hF⟩
