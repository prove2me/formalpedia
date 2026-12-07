-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.unkill_exponent_zero_rate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:29:08.366589+00:00
-- url     : https://prove2.me/submissions/0a887f1a-83d0-400d-ac44-c5936d19d395

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (ζ : Ω → Mass) (T : Mechanism.Parameters)
    (hExp : HasKilledLaplaceExponent X ζ T)
    (hAe : ∀ x : ℝ, ∀ᵐ w ∂X.law x, ζ w = ⊤) :
    HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T := by
  intro x t q
  rw [← hExp x t q]
  apply lintegral_congr_ae
  filter_upwards [hAe x] with w hw
  rw [hw]
