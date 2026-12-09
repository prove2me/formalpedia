-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4FeedbackGridActionMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:47:08.774887+00:00
-- url     : https://prove2.me/submissions/46fce607-4a67-433c-af50-480accc2d66a

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Data.Real.Basic

open MeasureTheory
set_option autoImplicit false

/-- Measurable feedback choices based on the funded pre-payment reserve
give measurable actions in the increasing node histories. They also give
a measurable rule on coordinate path space when the filtration is fixed
to that coordinate measurable space. -/
theorem solution {Ω : Type*} (𝓖 : ℕ → MeasurableSpace Ω) (h𝓖 : Monotone 𝓖)
    (R : ℕ → Ω → ℝ) (hR : ∀ i, Measurable[𝓖 i] (R i))
    (a : ℕ → ℝ → ℝ) (ha : ∀ i, Measurable (a i))
    (hFund : ∀ i z, 0 ≤ a i z ∧ a i z ≤ max 0 z) :
    let B : ℕ → Ω → ℝ := Nat.rec (fun _ => 0) (fun k b ω => b ω + a k (R k ω-b ω))
    let d (k : ℕ) (ω : Ω) := a k (R k ω-B k ω)
    (∀ i, Measurable[𝓖 i] (B i) ∧ Measurable[𝓖 i] (d i)) ∧
    ∀ i ω, 0 ≤ d i ω ∧ d i ω ≤ max 0 (R i ω-B i ω) := by
  dsimp only
  let B : ℕ → Ω → ℝ := Nat.rec (fun _ => 0) (fun k b ω => b ω + a k (R k ω-b ω))
  let d (k : ℕ) (ω : Ω) := a k (R k ω-B k ω)
  have hB (i : ℕ) : Measurable[𝓖 i] (B i) := by
    induction i with
    | zero => exact measurable_const
    | succ i ih =>
      have h : Measurable[𝓖 i] (fun ω => B i ω + a i (R i ω-B i ω)) :=
        ih.add ((ha i).comp ((hR i).sub ih))
      exact h.mono (h𝓖 i.le_succ) le_rfl
  exact ⟨fun i => ⟨hB i,(ha i).comp ((hR i).sub (hB i))⟩,
    fun i ω => hFund i (R i ω-B i ω)⟩
