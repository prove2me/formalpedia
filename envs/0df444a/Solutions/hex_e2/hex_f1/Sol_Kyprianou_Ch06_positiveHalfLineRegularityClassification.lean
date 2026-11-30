-- Prove2me | solution 1 for Kyprianou.Ch06.positiveHalfLineRegularityClassification
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:11:20.317134+00:00
-- url     : https://prove2.me/submissions/e5e4c24e-e517-4705-ac9e-8850a3f1a35d

import Theorems.hex_1d.hex_82.Thm_Kyprianou_Ch06_WorkerA_bvNonzeroDriftEntranceClassification
import Theorems.hex_7b.hex_49.Thm_Kyprianou_Ch06_WorkerA_bvZeroDriftBertoinCriterion
import Theorems.hex_4e.hex_cd.Thm_Kyprianou_Ch06_WorkerA_positiveRegularityUBV
import Theorems.hex_94.hex_53.Thm_Kyprianou_Ch06_WorkerA_subordinatorNonCompoundOpenSpitzer
import Theorems.hex_26.hex_48.Thm_Kyprianou_Ch06_spitzerOpenRegularityCriterion
open MeasureTheory Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Assemble the Spitzer and variation branches without changing the source claim. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b d : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hDrift : (sigma2 = 0 ∧
      (∫⁻ x in {x : Real | |x| < 1},
        ENNReal.ofReal |x| ∂nu) < ⊤) →
      d = b - ∫ x in {x : Real | |x| < 1}, x ∂nu)
    (hNonCompound : ¬ IsCompoundPoissonProcess P X) :
    (IsRegularFor P X 0 (Set.Ioi 0) ↔
      PositiveOccupationDiverges P X) ∧
    (PositiveOccupationDiverges P X ↔
      (¬ (sigma2 = 0 ∧
        (∫⁻ x in {x : Real | |x| < 1},
          ENNReal.ofReal |x| ∂nu) < ⊤)) ∨
      ((sigma2 = 0 ∧
        (∫⁻ x in {x : Real | |x| < 1},
          ENNReal.ofReal |x| ∂nu) < ⊤) ∧ 0 < d) ∨
      ((sigma2 = 0 ∧
        (∫⁻ x in {x : Real | |x| < 1},
          ENNReal.ofReal |x| ∂nu) < ⊤) ∧
        d = 0 ∧
        (∫⁻ x in Set.Ioo (0 : Real) 1,
          (ENNReal.ofReal x) /
            (∫⁻ y in Set.Ioo (0 : Real) x,
              nu (Set.Iio (-y)) ∂volume) ∂nu) = ⊤)) := by
  have hSet : {x : Real | |x| < 1} = Set.Ioo (-1 : Real) 1 := by
    ext x
    exact (abs_lt : |x| < (1 : Real) ↔ -(1 : Real) < x ∧ x < 1)
  simp only [hSet] at hDrift ⊢
  have hSpitzer : IsRegularFor P X 0 (Set.Ioi 0) ↔ PositiveOccupationDiverges P X := by
    by_cases hS : IsSubordinatorProcess P X
    · obtain ⟨hr, hi⟩ := WorkerA.subordinatorNonCompoundOpenSpitzer P X hX hS hNonCompound
      exact iff_of_true hr hi
    · exact spitzerOpenRegularityCriterion P X hX hS
  refine ⟨hSpitzer, hSpitzer.symm.trans ?_⟩
  by_cases hBV : sigma2 = 0 ∧
      (∫⁻ x in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤
  · have hd := hDrift hBV
    by_cases hz : d = 0
    · have hRatio := WorkerA.bvZeroDriftBertoinCriterion P X hX b sigma2 nu
        hTriplet hBV (hd.symm.trans hz) hNonCompound
      simpa [hBV, hz] using hRatio
    · have hSign := (WorkerA.bvNonzeroDriftEntranceClassification P X hX b sigma2 nu
        hTriplet hBV (fun h => hz (hd.trans h))).2
      simpa [hBV, hz, ← hd] using hSign
  · have hReg := WorkerA.positiveRegularityUBV P X hX b sigma2 nu hTriplet hBV
    simp [hBV, hReg]
