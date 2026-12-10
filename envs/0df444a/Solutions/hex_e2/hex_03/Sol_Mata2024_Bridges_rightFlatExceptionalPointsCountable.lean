-- Prove2me | solution 1 for Mata2024.Bridges.rightFlatExceptionalPointsCountable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:47:37.145068+00:00
-- url     : https://prove2.me/submissions/fcf129e7-51af-4f93-8830-5622d007ee9d

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (S : ℝ→ℝ) (hS : Monotone S) (A : Set ℝ)
    (hFlat : ∀ t ∈ A, ∃ u>t, S u = S t) :
    {t ∈ A | ¬ ∃ q : ℚ, (q:ℝ) < t ∧ S q = S t}.Countable := by
  let B : Set ℝ := {t ∈ A | ¬ ∃ q : ℚ, (q:ℝ) < t ∧ S q = S t}
  have H (t : B) : ∃ q : ℚ, (t:ℝ) < (q:ℝ) ∧ S q = S t := by
    obtain ⟨u,hu,he⟩ := hFlat t t.2.1
    obtain ⟨q,hqt,hqu⟩ := exists_rat_btwn hu
    exact ⟨q,hqt,le_antisymm ((hS hqu.le).trans_eq he) (hS hqt.le)⟩
  choose q hq hS_eq using H
  have H' (t u : B) (h : (t:ℝ)<(u:ℝ)) (he : q t = q u) : False := by
    obtain ⟨p,hpt,hpu⟩ := exists_rat_btwn h
    have hu : (u:ℝ) < (q t:ℝ) := he ▸ hq u
    have e₁ : S p = S t := le_antisymm ((hS (hpu.trans hu).le).trans_eq (hS_eq t)) (hS hpt.le)
    have e₂ : S u = S t := le_antisymm ((hS hu.le).trans_eq (hS_eq t)) (hS h.le)
    exact u.2.2 ⟨p,hpu,e₁.trans e₂.symm⟩
  have he : Injective q := by
    intro t u e
    apply Subtype.ext
    rcases lt_trichotomy (t:ℝ) (u:ℝ) with h | h | h
    · exact (H' t u h e).elim
    · exact h
    · exact (H' u t h e.symm).elim
  exact Set.countable_coe_iff.mp (he.countable)
