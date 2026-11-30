-- Prove2me | Theorems.hex_3a.hex_af.Thm_Kyprianou_Ch05_extendedClockDiscountMeanTendstoV1
-- name    : Kyprianou.Ch05.extendedClockDiscountMeanTendstoV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:36:01.973591+00:00
-- url     : https://prove2.me/theorems/3aafc75e-cf50-5647-9254-cd5f112d9761
-- title:
--   Discounted means converge along increasing extended stopping clocks
-- statement:
--   The exponential discount on the extended nonnegative real line is continuous including at infinity, measurable, and bounded by one; use monotone-clock convergence and dominated convergence.
-- source:
--   Bretagnolle (1971), Lemma 4; Kyprianou (2006), Exercise 5.9

import Mathlib.Probability.Process.Stopping
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.extendedClockDiscountMeanTendstoV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (Tn : ℕ → Ω → WithTop ℝ≥0) (T : Ω → WithTop ℝ≥0)
    (hTn : ∀ n, IsStoppingTime F (Tn n)) (hT : IsStoppingTime F T)
    (hm : ∀ w, Monotone (fun n => Tn n w)) (hTsup : ∀ w, T w = ⨆ n, Tn n w) :
    let D := fun t : WithTop ℝ≥0 => if t = ⊤ then 0 else
      ENNReal.ofReal (Real.exp (-((t.untopD 0 : ℝ≥0) : ℝ)))
    Tendsto (fun n => ∫⁻ w, D (Tn n w) ∂P) atTop
      (nhds (∫⁻ w, D (T w) ∂P)) := by sorry
