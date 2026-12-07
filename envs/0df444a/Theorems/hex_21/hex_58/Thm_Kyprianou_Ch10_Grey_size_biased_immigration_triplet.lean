-- Prove2me | Theorems.hex_21.hex_58.Thm_Kyprianou_Ch10_Grey_size_biased_immigration_triplet
-- name    : Kyprianou.Ch10.Grey.size_biased_immigration_triplet
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:33:56.934774+00:00
-- url     : https://prove2.me/theorems/21581ffa-b2a5-54b0-96ac-273f4cab4522
-- title:
--   The size-biased immigration Lévy measure has a genuine subordinator triplet
-- statement:
--   Multiply the branching jump measure by the jump size. Small jumps are controlled by the original second-order condition, large jumps by the finite first moment, and the Gaussian variance becomes immigration drift.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (sizeBiasedImmigration)

theorem Kyprianou.Ch10.Grey.size_biased_immigration_triplet (T : Mechanism.Parameters) (hM : FiniteLargeJumpFirstMoment T) :
    ∃ I : Immigration.Parameters, I.drift = T.gaussianVariance ∧
      I.jumps = T.jumps.withDensity (fun z : Time => (z : Mass)) ∧
      ∀ θ : Time, Immigration.phi I θ = sizeBiasedImmigration T θ := by sorry
