-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.closedOpenRegularityZeroDriftInfinite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:35:52.393444+00:00
-- url     : https://prove2.me/submissions/f1619d24-a788-4463-acb0-efc8a9ae91cd

import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_0d.hex_88.Thm_Kyprianou_Ch05_exercise59ZeroDriftPolarPoints
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Transfer positive-time polarity from the normalised Chapter 6 path. -/
theorem ch06_audit_polar_positive_time
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (T : LevyKhintchineTriple)
    (hT : ∀ (t : NNReal) (xi : ℝ),
      charFun (P.map (fun w => if t = 0 then 0 else X t w)) xi =
        Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent T xi))
    (hBV : T.gaussianVariance = 0 ∧
      (∫⁻ z in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal |z| ∂T.levyMeasure) < ⊤)
    (hDrift : T.drift - (∫ z in Set.Ioo (-1 : ℝ) 1, z ∂T.levyMeasure) = 0)
    (hInf : T.levyMeasure Set.univ = ⊤) (x : ℝ) :
    P {w | ∃ t : NNReal, 0 < t ∧ X t w = x} = 0 := by
  have h := (Kyprianou.Ch05.exercise59ZeroDriftPolarPoints P
    (fun t w => if t = 0 then 0 else X t w)
    (Kyprianou.Ch06.Bridges.realLevySourceToPublished P X hX)
    T hT hBV hDrift hInf).1 x
  have heq : {w | ∃ t : NNReal, 0 < t ∧ X t w = x} =
      {w | ∃ t : NNReal, 0 < t ∧ (if t = 0 then 0 else X t w) = x} := by
    ext w
    constructor
    · rintro ⟨t, ht, hx⟩
      exact ⟨t, ht, by simpa [ne_of_gt ht] using hx⟩
    · rintro ⟨t, ht, hx⟩
      exact ⟨t, ht, by simpa [ne_of_gt ht] using hx⟩
  rw [heq]
  exact h

/-- In the zero-physical-drift, infinite-activity BV branch, the
closed and open positive half-lines have identical strict entrance times
almost surely, so their regularities coincide. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : ℝ) (sigma2 : NNReal) (nu : Measure ℝ)
    (hT : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hBV : sigma2 = 0 ∧
      (∫⁻ z in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal |z| ∂nu) < ⊤)
    (hDrift : b - (∫ z in Set.Ioo (-1 : ℝ) 1, z ∂nu) = 0)
    (hInf : nu Set.univ = ⊤) :
    Kyprianou.Ch06.IsRegularFor P X 0 (Set.Ici 0) ↔
      Kyprianou.Ch06.IsRegularFor P X 0 (Set.Ioi 0) := by
  obtain ⟨T, hb, hs, hn, hchar⟩ :=
    Kyprianou.Ch06.Bridges.tripletToPublished P X b sigma2 nu hX.1 hT
  have hnorm := Kyprianou.Ch06.Bridges.genericZeroNormalisation P X hX.2.1
  have hcharN (t : NNReal) (xi : ℝ) :
      charFun (P.map (fun w => if t = 0 then 0 else X t w)) xi =
        Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent T xi) := by
    have heq : (fun w => if t = 0 then 0 else X t w) =ᵐ[P] X t := by
      filter_upwards [hnorm] with w hw using hw t
    rw [Measure.map_congr heq, hchar]
  have hp := ch06_audit_polar_positive_time P X hX T hcharN
    (by simpa [hs, hn] using hBV) (by simpa [hb, hn] using hDrift)
    (by simpa [hn] using hInf) 0
  have hno : ∀ᵐ w ∂P, ¬ ∃ t : NNReal, 0 < t ∧ X t w = 0 := by
    rw [ae_iff]
    simpa only [not_not] using hp
  have heq : ∀ᵐ w ∂P,
      Kyprianou.Ch06.firstEntranceTime X 0 (Set.Ici 0) w =
        Kyprianou.Ch06.firstEntranceTime X 0 (Set.Ioi 0) w := by
    filter_upwards [hno] with w hw
    have hset : {t : NNReal | 0 < t ∧ (0 : ℝ) + X t w ∈ Set.Ici 0} =
        {t : NNReal | 0 < t ∧ (0 : ℝ) + X t w ∈ Set.Ioi 0} := by
      ext t
      change (0 < t ∧ 0 ≤ (0 : ℝ) + X t w) ↔
        (0 < t ∧ 0 < (0 : ℝ) + X t w)
      simp only [zero_add]
      constructor
      · rintro ⟨ht, hge⟩
        exact ⟨ht, lt_of_le_of_ne hge (Ne.symm (fun h => hw ⟨t, ht, h⟩))⟩
      · rintro ⟨ht, hpos⟩
        exact ⟨ht, hpos.le⟩
    simp only [Kyprianou.Ch06.firstEntranceTime, hset]
  have hevents : {w | Kyprianou.Ch06.firstEntranceTime X 0 (Set.Ici 0) w = 0}
      =ᵐ[P] {w | Kyprianou.Ch06.firstEntranceTime X 0 (Set.Ioi 0) w = 0} := by
    filter_upwards [heq] with w hw
    change (Kyprianou.Ch06.firstEntranceTime X 0 (Set.Ici 0) w = 0) =
      (Kyprianou.Ch06.firstEntranceTime X 0 (Set.Ioi 0) w = 0)
    rw [hw]
  unfold Kyprianou.Ch06.IsRegularFor
  rw [measure_congr hevents]
