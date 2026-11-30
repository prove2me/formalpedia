-- Prove2me | solution 1 for Avram2004.EX.S_W_mono
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:05:10.819817+00:00
-- url     : https://prove2.me/submissions/26e7b55a-cf36-4fa8-8018-193b6c38cda0

import Definitions.hex_4a.hex_cf.Def_Avram2004_EX_Defs

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.SHAPE

open Avram2004.Markov92562e40 Avram2004.EX

theorem S_W_mono_pf {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) : Monotone (WW P X q) := by
  show Monotone (Shared.W P X 0 q)
  rw [W_eq_Wq 𝓕 P X hX hq]
  intro x y hxy
  by_cases hx : x ≤ 0
  · have h0 : Wq P X q x = 0 := by unfold Wq; rw [if_pos hx]
    rw [h0]; exact Wq_nonneg 𝓕 P X hX hq y
  · have hy : ¬ y ≤ 0 := fun h => hx (hxy.trans h)
    have hκ := kap_pos 𝓕 P X hX hq
    unfold Wq
    rw [if_neg hx, if_neg hy]
    have h1 : (Gq P X q x).toReal ≤ (Gq P X q y).toReal :=
      ENNReal.toReal_mono (Gq_ne_top 𝓕 P X hX hq y) (Gq_mono P X q hxy)
    have h2 : Real.exp (kap P X q * x) ≤ Real.exp (kap P X q * y) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hκ.le)
    have h3 : 0 ≤ (Gq P X q x).toReal := ENNReal.toReal_nonneg
    apply mul_le_mul (mul_le_mul_of_nonneg_left h2 hκ.le) h1 h3 (by positivity)


end Avram2004.EX.SHAPE

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Avram2004 Avram2004.EX Avram2004.Markov92562e40

theorem solution {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) : Monotone (WW P X q) :=
  @Avram2004.EX.SHAPE.S_W_mono_pf Ω m 𝓕 P _ X hX q hq
