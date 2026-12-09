-- Prove2me | Theorems.hex_1b.hex_8f.Thm_Noba2021_Bridges_levyPositiveBarrierCumulativeBound
-- name    : Noba2021.Bridges.levyPositiveBarrierCumulativeBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:50:45.21775+00:00
-- url     : https://prove2.me/theorems/1b8fea53-ede9-588a-94b8-a03096648cab
-- title:
--   Positive-width reflected cash has a linear expected cumulative bound
-- statement:
--   Use dyadic right-hand rounding and Fatou to transfer the uniform grid bound to true double reflection.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_03.hex_f2.Thm_Noba2021_Bridges_policyBarrierPathBundle
import Theorems.hex_db.hex_84.Thm_Noba2021_Bridges_largerBandCanonicalMatch
import Theorems.hex_8d.hex_1f.Thm_Noba2021_Bridges_reflectionApproximationLower
import Theorems.hex_13.hex_4b.Thm_Noba2021_Bridges_levyGridBoundActual
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.levyPositiveBarrierCumulativeBound {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Base M) (a x : ℝ) (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℕ,
      (∫⁻ ω, ENNReal.ofReal ((barrier M a x).L (T:ℝ≥0) ω) ∂P) ≤
          ENNReal.ofReal (|x|+a/4+B*(T:ℝ)) ∧
      (∫⁻ ω, ENNReal.ofReal ((barrier M a x).R (T:ℝ≥0) ω) ∂P) ≤
          ENNReal.ofReal (|x|+a/4+B*(T:ℝ)) := by sorry
