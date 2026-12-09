-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.measurableENNRealExtendSubtype
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:53:24.204423+00:00
-- url     : https://prove2.me/submissions/1f2f5714-84be-467c-a643-42054d9c39a6

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false

/-- A nonnegative extended-real measurable functional on an arbitrary
induced-measurable subtype extends to the full ambient measurable space.
The subtype need not itself be a measurable set. -/
theorem solution {α : Type*} [m : MeasurableSpace α] (A : Set α)
    (f : A → ℝ≥0∞) (hf : Measurable f) :
    ∃ g : α → ℝ≥0∞, Measurable g ∧ ∀ x : A, g x.1 = f x := by
  revert f
  apply Measurable.ennreal_induction
  · intro c s hs
    obtain ⟨S,hS,hEq⟩ := MeasurableSpace.measurableSet_comap.mp hs
    refine ⟨S.indicator (fun _ => c), measurable_const.indicator hS, ?_⟩
    intro x
    rw [←hEq]
    rfl
  · intro f g _ _ _ hf hg
    obtain ⟨F,hF,hFe⟩ := hf
    obtain ⟨G,hG,hGe⟩ := hg
    exact ⟨F+G,hF.add hG,fun x => by simp [hFe x,hGe x]⟩
  · intro f hf _ hIH
    choose G hG hGe using hIH
    refine ⟨fun y => ⨆ n, G n y, Measurable.iSup hG,?_⟩
    intro x
    simp only [hGe, iSup_apply]
