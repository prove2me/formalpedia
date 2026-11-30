-- Prove2me | Theorems.hex_09.hex_13.Thm_Kyprianou_Ch06_WorkerC1_delayedContactInGivenFiltration
-- name    : Kyprianou.Ch06.WorkerC1.delayedContactInGivenFiltration
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:07:39.015052+00:00
-- url     : https://prove2.me/theorems/0913b664-250a-4657-bcac-37aa50a5a1cb
-- title:
--   Attained delayed maximum contact times in the given filtration
-- statement:
--   The first maximum contact at or after a deterministic delay is a stopping time in any complete filtration to which the Lévy process is adapted; finite values are almost surely attained contacts.
-- source:
--   Kyprianou (2006), Theorem 6.7 and Theorem 3.1.

import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_57.hex_3f.Thm_Kyprianou_Ch03_snlCommonVersionFiltrationFieldsV1
import Theorems.hex_15.hex_1f.Thm_Kyprianou_Ch06_WorkerC_delayedContactStopNatural
import Theorems.hex_3d.hex_15.Thm_Kyprianou_Ch06_WorkerC_delayedContactRawPathFunctional
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06


open Set ProbabilityTheory
open scoped Topology

theorem Kyprianou.Ch06.WorkerC1.delayedContactInGivenFiltration
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F)
    (hComplete : ∀ t (A : Set Omega), P A = 0 → MeasurableSet[F t] A)
    (hAdapted : ∀ t, Measurable[F t] (X t))
    (a : NNReal) :
    let D : Omega → WithTop NNReal := fun w =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
        {t | a ≤ t ∧ t ∈ MaximumContactTimes X w})
    IsStopTime F D ∧
      (∀ᵐ w ∂P, D w ≠ ⊤ → a ≤ (D w).untopD 0 ∧
        (D w).untopD 0 ∈ MaximumContactTimes X w) := by
  sorry
