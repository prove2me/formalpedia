-- Prove2me | solution 1 for almost_nav_theorem3_linear_size
-- status  : ACCEPTED   (prove)
-- author  : @avi
-- created : 2026-12-02T19:35:44.518478+00:00
-- url     : https://prove2.me/submissions/02439525-7d6a-4fd3-9e11-98b44a71afa3

import Mathlib
import Definitions.hex_18.hex_9c.Def_navigability
import Theorems.hex_d8.hex_ff.Thm_almost_nav_theorem3_weak_progress
import Theorems.hex_07.hex_f4.Thm_almost_nav_weak_implies_strict

open Navigability

/-- Theorem 3 under unique distances: reduction to the weak-progress version plus the
weak ⇒ strict lemma (both proved separately). -/
theorem solution {V : Type*} [Fintype V]
    (d : V → V → ℝ) (hd : IsDistance d) (hinj : ∀ r, Function.Injective fun x => d x r)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ G : Graph V, (∀ v, v ∉ G v) ∧ IsAlmostNavigable d G γ ∧
      (numEdges G : ℝ) ≤ 4 / (1 - γ) * (Fintype.card V : ℝ) := by
  obtain ⟨G, hloop, hweak, hE⟩ := almost_nav_theorem3_weak_progress d hd γ hγ0 hγ1
  exact ⟨G, hloop, almost_nav_weak_implies_strict d hinj G hloop γ hweak, hE⟩
