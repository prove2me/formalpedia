-- Prove2me | Theorems.hex_23.hex_97.Thm_Noba2021_Bridges_canonicalBarrierCashMeasurable
-- name    : Noba2021.Bridges.canonicalBarrierCashMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:33:10.935041+00:00
-- url     : https://prove2.me/theorems/239797e7-affb-53ab-9156-d2a8373d48db
-- title:
--   Canonical barrier cash is jointly measurable in reserve and future path
-- statement:
--   Use measurable coordinates of both Skorokhod regulators on the càdlàg path subtype, the discounted cumulative-cash Laplace identity, and a measurable ambient extension.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_0f.hex_e8.Thm_Noba2021_Bridges_positiveWidthReflectionPath
import Theorems.hex_23.hex_ff.Thm_Noba2021_Bridges_cappedFiltrationCoordinate
import Theorems.hex_43.hex_34.Thm_Noba2021_Bridges_negativeTimeRegulatorZero
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Theorems.hex_b3.hex_8b.Thm_Noba2021_Bridges_cashCumulativeLaplace
import Theorems.hex_b9.hex_b3.Thm_Noba2021_Bridges_measurableENNRealSubtypeExtension
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.canonicalBarrierCashMeasurable (a q : ℝ) (ha : 0 < a) (hq : 0 < q) :
    ∃ L R : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable L ∧ Measurable R ∧
      ∀ x : ℝ, ∀ p : ℝ≥0 → ℝ, IsCadlag p →
        let Y (t : ℝ) := if t < 0 then 0 else x+p t.toNNReal
        L (x,p)=discountedIntegral q (fun t => Lst Y a t) ∧
        R (x,p)=discountedIntegral q (fun t => Rst Y a t) := by sorry
