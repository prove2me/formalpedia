-- Prove2me | solution 1 for Kyprianou.Ch03.canonicalConsistentDensityExtensionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-24T22:55:30.859666+00:00
-- url     : https://prove2.me/submissions/4b83994d-efee-4a22-9069-536b9bd35598

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_f5.hex_17.Def_Kyprianou_Ch03_EsscherDensity
import Definitions.hex_a8.hex_98.Def_PerfCorrMSQ_NaturalFiltration
import Theorems.hex_48.hex_62.Thm_Kyprianou_Ch03_canonicalDensityProjectiveProductV1
import Theorems.hex_1f.hex_57.Thm_Kyprianou_Ch03_canonicalDensityProjectiveZeroTransferV1
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch03

theorem solution
    (P : Measure {path : NNReal → ℝ // path 0 = 0})
    (X : NNReal → {path : NNReal → ℝ // path 0 = 0} → ℝ)
    (hCoordinate : ∀ t w, X t w = w.val t)
    (Z : NNReal → {path : NNReal → ℝ // path 0 = 0} → ℝ)
    (hNonneg : ∀ t w, 0 ≤ Z t w)
    (hInt : ∀ t, Integrable (Z t) P)
    (hUnit : ∀ t, (∫ w, Z t w ∂P) = 1)
    (hCons : ∀ s t : NNReal, s ≤ t → ∀ A,
      MeasurableSet[PerfCorrMSQ.natFiltr X s] A →
      (∫ w, A.indicator (Z t) w ∂P) = (∫ w, A.indicator (Z s) w ∂P))
 :
    ∃ Q : Measure {path : NNReal → ℝ // path 0 = 0}, Q Set.univ = 1 ∧
      ∀ (t : NNReal) (A : Set {path : NNReal → ℝ // path 0 = 0}),
        MeasurableSet[PerfCorrMSQ.natFiltr X t] A →
        Q A = ENNReal.ofReal (∫ w, A.indicator (Z t) w ∂P) := by
  obtain ⟨μ, hμ, hProj⟩ :=
    Kyprianou.Ch03.canonicalDensityProjectiveProductV1 P X hCoordinate Z hNonneg hInt hUnit hCons
  letI := hμ
  exact Kyprianou.Ch03.canonicalDensityProjectiveZeroTransferV1
    P X hCoordinate Z hNonneg hInt hUnit hCons μ hProj
