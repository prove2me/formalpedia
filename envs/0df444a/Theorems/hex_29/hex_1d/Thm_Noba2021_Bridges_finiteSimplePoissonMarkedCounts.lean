-- Prove2me | Theorems.hex_29.hex_1d.Thm_Noba2021_Bridges_finiteSimplePoissonMarkedCounts
-- name    : Noba2021.Bridges.finiteSimplePoissonMarkedCounts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:01.269724+00:00
-- url     : https://prove2.me/theorems/291da66e-40a4-56e0-8537-1d54f78ba952
-- title:
--   Rectangular marked-count process of a simple Poisson measure
-- statement:
--   Build the exact marked point-process count interface from the simple Poisson random measure.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Theorems.hex_13.hex_cd.Thm_Noba2021_Bridges_locallyFiniteAtomicCounts
import Theorems.hex_75.hex_96.Thm_Noba2021_Bridges_finiteAtomicRectangularIncrements
import Theorems.hex_ac.hex_87.Thm_Noba2021_Bridges_finitePoissonStripNatLaw
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

theorem Noba2021.Bridges.finiteSimplePoissonMarkedCounts {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (N : Ω → Measure (ℝ≥0 × ℝ))
    (hN : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P
      ((Measure.map Real.toNNReal (volume.restrict (Ici (0:ℝ)))).prod ν) N)
    (hA : ∀ᵐ ω ∂P, ∃ A : Set (ℝ≥0 × ℝ), (∀ t : ℝ≥0, Set.Finite {p : ℝ≥0 × ℝ | p ∈ A ∧ p.1 ≤ t}) ∧
       N ω = Measure.sum (fun a : A => Measure.dirac a.val)) :
    Kyprianou.Ch06.IsMarkedPoissonPointProcess P ν
      (fun ω t B => ⌊(N ω (Ioc 0 t ×ˢ B)).toReal⌋₊) := by sorry
