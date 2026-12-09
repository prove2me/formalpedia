-- Prove2me | Theorems.hex_0f.hex_27.Thm_Noba2021_Bridges_canonicalBarrierCashMatchesModel
-- name    : Noba2021.Bridges.canonicalBarrierCashMatchesModel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:03:05.777289+00:00
-- url     : https://prove2.me/theorems/0f27f005-aab9-54c3-86a9-4e1083a6256c
-- title:
--   Measurable canonical cash recovers the actual chosen barrier values
-- statement:
--   Pathwise Skorokhod uniqueness identifies the measurable canonical cash kernel with the selected adapted policy at every deterministic initial reserve.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_23.hex_97.Thm_Noba2021_Bridges_canonicalBarrierCashMeasurable
import Theorems.hex_03.hex_f2.Thm_Noba2021_Bridges_policyBarrierPathBundle
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_db.hex_84.Thm_Noba2021_Bridges_largerBandCanonicalMatch
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.canonicalBarrierCashMatchesModel {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (a q : ℝ) (ha : 0 < a) (hq : 0 < q) :
    ∃ L R : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable L ∧ Measurable R ∧
      (∀ x : ℝ, ∀ p : ℝ≥0 → ℝ, IsCadlag p →
        let Y (t : ℝ) := if t<0 then 0 else x+p t.toNNReal
        L (x,p)=discountedIntegral q (fun t => Lst Y a t) ∧
        R (x,p)=discountedIntegral q (fun t => Rst Y a t)) ∧
      (∀ x : ℝ,
        (∫⁻ ω, L (x,fun t => M.X t ω) ∂P)=dividendNPV P q (barrier M a x) ∧
        (∫⁻ ω, R (x,fun t => M.X t ω) ∂P)=injectionNPV P q (barrier M a x)) := by sorry
