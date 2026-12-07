-- Prove2me | Theorems.hex_45.hex_8e.Thm_Kyprianou_Ch10_LampertiRepair_forward_decoder_gives_actual_transition
-- name    : Kyprianou.Ch10.LampertiRepair.forward_decoder_gives_actual_transition
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:21:56.337963+00:00
-- url     : https://prove2.me/theorems/458e7107-dcd1-52da-a474-7e1302995f25
-- title:
--   The forward decoder produces the original transition law
-- statement:
--   Starting the actual driver at each finite population size gives the corresponding transition under the reciprocal decoder.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiRepair.forward_decoder_gives_actual_transition {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (kill : Ω → Mass) (hk : Measurable kill)
    (x : ℝ) (t : Time) :
    let S := {g : Time → ℝ | ∀ r : Time, ContinuousWithinAt g (Ici r) r}
    let Z (w : Ω) : S := ⟨fun r => X.path 0 w - X.path r w,
      fun r => tendsto_const_nhds.sub (hX.1 w r)⟩
    let V (s : Time) (p : ℝ × (S × Mass)) := p.1 - p.2.1.val s
    let D (p : ℝ × (S × Mass)) : Mass :=
      let θ := Clock.inverse (Clock.reciprocal V p) (t : Mass)
      let τ := Levy.firstStrictNegative V p
      if p.2.2 ≠ ⊤ ∧ p.2.2 ≤ θ then ⊤
      else if τ ≠ ⊤ ∧ τ ≤ θ then 0
      else if θ = ⊤ then ⊤
      else ENNReal.ofReal (V θ.toNNReal p)
    ∀ Q : Measure (S × Mass), SFinite Q →
      Measurable D →
      (X.law x).map (fun w => (Z w,kill w)) = Q →
      (X.law x).map (fun w => lampertiForward X kill w t) =
        Q.map (fun v => D (x,v)) ∧
      ∀ B : Set Mass, MeasurableSet B → Measurable (fun y : ℝ => Q.map (fun v => D (y,v)) B) := by
  sorry
