-- Prove2me | Theorems.hex_43.hex_9b.Thm_Kyprianou_Ch10_LampertiRepair_assemble_original_restored_driver_across_starts
-- name    : Kyprianou.Ch10.LampertiRepair.assemble_original_restored_driver_across_starts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:56:38.89308+00:00
-- url     : https://prove2.me/theorems/439b0854-d8d5-5be0-af2b-879b570f249c
-- title:
--   Per-start restored paths assemble into one genuine measurable path family
-- statement:
--   Clean the single almost-sure càdlàg event at each starting state, then use the disjoint probability fibres and preserve all path and killing coordinates.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.MeasurableSpace.Pi
open MeasureTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.assemble_original_restored_driver_across_starts {D Ω : Type} [MeasurableSpace D] [MeasurableSpace Ω]
    (P : ℝ → Measure D) (hP : ∀ x, IsProbabilityMeasure (P x))
    (V : ℝ → Time → D → ℝ) (K : ℝ → D → Mass) (π : ℝ → D → Ω)
    (hV : ∀ x t, Measurable (V x t)) (hK : ∀ x, Measurable (K x)) (hπ : ∀ x, Measurable (π x))
    (hInit : ∀ x, ∀ᵐ w ∂P x, V x 0 w = x)
    (hCadlag : ∀ x, ∀ᵐ w ∂P x,
      (∀ t, ContinuousWithinAt (fun s => V x s w) (Ici t) t) ∧
        ∀ t : Time, 0 < t → ∃ l : ℝ, Tendsto (fun s => V x s w) (𝓝[<] t) (𝓝 l) ∧ l ≤ V x t w)
    (Y : Ω → Time → Option ℝ)
    (hCopy : ∀ x : Time, 0 < x → ∀ᵐ w ∂P (x : ℝ), ∀ t : Time,
      Killing.atLifetime (V (x : ℝ))
        (Killing.firstLifetime (Levy.firstStrictNegative (V (x : ℝ))) (K (x : ℝ))) t w =
        Y (π (x : ℝ) w) t) :
    let S := Sigma (fun _ : ℝ => D)
    ∃ (X : Levy.PositiveJumpPaths S) (ζ : S → Mass) (lift : S → Ω),
      (∀ w t, ContinuousWithinAt (fun s => X.path s w) (Ici t) t) ∧
      Measurable ζ ∧ Measurable lift ∧
      (∀ x : ℝ, (X.law x).map (fun w => (ζ w,fun t => X.path t w)) =
        (P x).map (fun w => (K x w,fun t => V x t w))) ∧
      (∀ x : ℝ, (X.law x).map lift = (P x).map (π x)) ∧
      ∀ x : Time, 0 < x → ∀ᵐ w ∂X.law (x : ℝ), ∀ t : Time,
        Killing.atLifetime X.path (Killing.firstLifetime (Levy.firstStrictNegative X.path) ζ) t w =
          Y (lift w) t := by sorry
