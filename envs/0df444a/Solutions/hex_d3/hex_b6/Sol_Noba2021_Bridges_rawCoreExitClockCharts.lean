-- Prove2me | solution 1 for Noba2021.Bridges.rawCoreExitClockCharts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:13:37.51308+00:00
-- url     : https://prove2.me/submissions/f159a328-4838-4ffa-bcd0-70002407122a

import Theorems.hex_e7.hex_6f.Thm_Noba2021_Bridges_rawStrictPassageClockStopping
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (a x : ℝ) :
    ∃ U D : (ℝ≥0 → ℝ) → WithTop ℝ≥0, Measurable U ∧ Measurable D ∧
      ∀ p : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt p (Ici t) t) →
        U p=firstAbove (fun t (_ : Unit) => x+p t) a () ∧
        D p=firstBelow (fun t (_ : Unit) => x+p t) 0 () := by
  obtain ⟨U,hu,_,huC⟩ := Noba2021.Bridges.rawStrictPassageClockStopping a
  obtain ⟨D,hd,_,hdC⟩ := Noba2021.Bridges.rawStrictPassageClockStopping 0
  let L (p : ℝ≥0 → ℝ) (t : ℝ≥0) := x+p t
  let R (p : ℝ≥0 → ℝ) (t : ℝ≥0) := -(x+p t)
  have hl : Measurable L := measurable_pi_lambda _ (fun t =>
    measurable_const.add (measurable_pi_apply t))
  have hr : Measurable R := measurable_pi_lambda _ (fun t =>
    (measurable_const.add (measurable_pi_apply t) : Measurable (fun p : ℝ≥0 → ℝ => x+p t)).neg)
  refine ⟨U ∘ L,D ∘ R,hu.comp hl,hd.comp hr,?_⟩
  intro p h
  have H (t : ℝ≥0) : ContinuousWithinAt (L p) (Ici t) t := continuousWithinAt_const.add (h t)
  refine ⟨huC _ H,?_⟩
  change D (R p)=firstBelow (fun t (_ : Unit) => x+p t) 0 ()
  rw [hdC (R p) (fun t => (H t).neg)]
  simp only [firstAbove,firstBelow,R,neg_pos]
