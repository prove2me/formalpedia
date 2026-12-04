-- Prove2me | Theorems.hex_1a.hex_94.Thm_originalIntrinsicPositiveHeightCountHasGenuineKilledMeanV1
-- name    : originalIntrinsicPositiveHeightCountHasGenuineKilledMeanV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T00:25:03.719717+00:00
-- url     : https://prove2.me/theorems/1a942c8d-6410-5a46-879e-abe38579fbd7
-- title:
--   The actual positive-height ladder jump count has the genuine killed mean
-- statement:
--   The exact finite-label intrinsic actual count has mean equal to the survival integral times the genuine joint jump intensity on the indicated rectangle.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
import Theorems.hex_20.hex_78.Thm_genuineBivariatePathLawMatchesItsCanonicalPositivePoissonModelV1
import Theorems.hex_b1.hex_cb.Thm_equalLawMonotoneRealPairHasCanonicalStoppedProductV1
import Theorems.hex_50.hex_1e.Thm_originalIntrinsicCountEqualsSameStoppedModelRawCountV1
import Theorems.hex_f9.hex_aa.Thm_canonicalRawStoppedPositiveHeightCountHasExactMeanV1
import Theorems.hex_04.hex_6c.Thm_ProbabilityTheory_exists_isPoissonPointFamily
import Theorems.hex_69.hex_e6.Thm_Kyprianou_Ch05_positivePoissonDistinctActiveTimesV1GenericV1
import Theorems.hex_9f.hex_c0.Thm_actualFiniteStoppedLadderHasMonotoneRightEnvelopesV1
import Theorems.hex_23.hex_25.Thm_realLevyRunningMaximumPathwiseControlsV1
import Mathlib.MeasureTheory.Measure.NullMeasurable
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch05 Kyprianou.Ch06
open scoped ENNReal NNReal Classical
set_option autoImplicit false

theorem originalIntrinsicPositiveHeightCountHasGenuineKilledMeanV1
    {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Γ) [IsProbabilityMeasure Q]
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P.completion (fun (t : NNReal) (w : NullMeasurableSpace Ω P) => X t w))
    (Z : NNReal → Γ → NNReal × NNReal) (E : Γ → WithTop NNReal)
    (hZ : IsBivariateSubordinator Q Z) (hEm : Measurable E)
    (hEInd : IndepFun E (fun w t => Z t w) Q)
    (η dT dH : ℝ) (ν : Measure (ℝ × ℝ)) [SigmaFinite ν]
    (hSurv : ∀ s : NNReal, Q {w | (s:WithTop NNReal) < E w} =
      ENNReal.ofReal (Real.exp (-η*(s:ℝ))))
    (hTriplet : IsKilledBivariateSubordinator Q
      (fun t w => ((Z t w).1:ℝ)) (fun t w => ((Z t w).2:ℝ)) E η dT dH ν)
    (hStat : ∀ s t : NNReal,
      Q.map (fun w => (((Z (s+t) w).1:ℝ)-(Z s w).1,((Z (s+t) w).2:ℝ)-(Z s w).2)) =
      Q.map (fun w => (((Z t w).1:ℝ),((Z t w).2:ℝ))))
    (hInd : ∀ (n : ℕ) (ts : Fin (n+1) → NNReal), Monotone ts →
      iIndepFun (fun i : Fin n => fun w =>
        (((Z (ts i.succ) w).1:ℝ)-(Z (ts i.castSucc) w).1,
          ((Z (ts i.succ) w).2:ℝ)-(Z (ts i.castSucc) w).2)) Q) :
    let D (w : NullMeasurableSpace Ω P) := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
    let A (w : NullMeasurableSpace Ω P) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < D w then
        (inverseLocalTime L s w, (runningMaximum X ((inverseLocalTime L s w).untopD 0) w).toNNReal)
      else (⊤,⊤)
    let B (w : Γ) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < E w then (((Z s w).1:WithTop NNReal),((Z s w).2:WithTop NNReal)) else (⊤,⊤)
    let νAsc := ν.map (fun z : ℝ × ℝ => (z.1.toNNReal,z.2))
    Measurable A → Measure.map A P.completion = Measure.map B Q →
    ∀ (At : Set NNReal) (Ah : Set ℝ),
      MeasurableSet At → MeasurableSet Ah → (∀ v ∈ Ah, 0 < v) →
      ∀ h : ℝ, 0 < h →
      (∫⁻ w, (∑' s : NNReal, if 0 < s ∧ s ≤ h.toNNReal then
        let t := inverseLocalTime L s w
        let tl := inverseLocalTimeLeft L s w
        if t ≠ ⊤ ∧ tl ≠ ⊤ ∧
          t.untopD 0 - tl.untopD 0 ∈ At ∧
          runningMaximum X (t.untopD 0) w - sSup {a : ℝ | ∃ r : NNReal, r < s ∧
            inverseLocalTime L r w ≠ ⊤ ∧
            a = runningMaximum X ((inverseLocalTime L r w).untopD 0) w} ∈ Ah
        then (1:ENNReal) else 0 else 0) ∂P) =
      (∫⁻ s : ℝ in Ioc 0 h, ENNReal.ofReal (Real.exp (-η*s)) ∂volume) *
        νAsc {p | p.1 ∈ At ∧ p.2 ∈ Ah} := by sorry
