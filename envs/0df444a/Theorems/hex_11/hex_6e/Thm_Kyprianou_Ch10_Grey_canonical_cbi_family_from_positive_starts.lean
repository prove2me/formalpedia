-- Prove2me | Theorems.hex_11.hex_6e.Thm_Kyprianou_Ch10_Grey_canonical_cbi_family_from_positive_starts
-- name    : Kyprianou.Ch10.Grey.canonical_cbi_family_from_positive_starts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:27:46.622464+00:00
-- url     : https://prove2.me/theorems/116e39ff-f984-5cb7-b967-efba3fa2d42b
-- title:
--   A canonical CBI family includes a joint zero-start path law
-- statement:
--   Keep the actual laws for positive starts, add the cluster law at zero, and prove the zero-start initial population from its time-zero Laplace transform.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.canonical_cbi_family_from_positive_starts (P : Time → ProbabilityMeasure (Time → Mass))
    (I : Immigration.Parameters) (u : Time → Time → Time) (hU : ∀ s θ, u s θ ≤ θ)
    (hS : ∀ x : Time, 0 < x → (P x : Measure (Time → Mass)) {p | p 0 = (x : Mass)} = 1)
    (hL : ∀ (x : Time), 0 < x → ∀ t θ,
      (∫⁻ p, expNegMass θ (p t) ∂(P x : Measure (Time → Mass))) =
        expNegMass (u t θ) (x : Mass) *
        Immigration.expNegExtended (∫⁻ s in Icc (0 : ℝ) (t : ℝ),
          Immigration.phi I (u (t-Real.toNNReal s) θ) ∂volume)) :
    ∃ B : Immigration.CBIRaw (Time → Mass), Immigration.HasCBILaplace B I u ∧
      B.state = (fun t p => p t) ∧
      ∀ x : Time, 0 < x → B.original x = (P x : Measure (Time → Mass)) := by sorry
