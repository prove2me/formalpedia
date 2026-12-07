-- Prove2me | Theorems.hex_15.hex_7c.Thm_Kyprianou_Ch10_Grey_size_biased_cbi_laplace_positive_start
-- name    : Kyprianou.Ch10.Grey.size_biased_cbi_laplace_positive_start
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T21:39:32.727272+00:00
-- url     : https://prove2.me/theorems/157cdcdd-5419-5830-a3a2-a9b243b22983
-- title:
--   The original size-biased laws satisfy the exact CBI Laplace formula at each positive start
-- statement:
--   Evaluate the actual with-density law using the positive-parameter cumulant derivative. Reflect the immigration integral in time, and treat zero Laplace parameter and the zero branching mechanism explicitly.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
set_option maxHeartbeats 900000
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity sizeBiasedImmigration)

theorem Kyprianou.Ch10.Grey.size_biased_cbi_laplace_positive_start {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (hL : ∀ x t θ : Time, laplace Y x t θ = expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass))
    (hk : T.killing = 0) (ρ : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hn : 0 ≤ ρ)
    (I : Immigration.Parameters) (hI : ∀ θ : Time, Immigration.phi I θ = sizeBiasedImmigration T θ)
    (x t θ : Time) (hx : 0 < x) :
    (∫⁻ w, expNegMass θ (Y.process t w) ∂ (Y.law x).withDensity (populationDensity Y ρ x t)) =
      expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass) *
      Immigration.expNegExtended (∫⁻ s in Icc (0 : ℝ) (t : ℝ),
        Immigration.phi I (Real.toNNReal (u ((t-Real.toNNReal s : Time) : ℝ) θ)) ∂volume) := by sorry
