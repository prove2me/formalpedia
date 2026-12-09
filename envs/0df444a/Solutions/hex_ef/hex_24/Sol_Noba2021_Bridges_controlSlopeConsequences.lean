-- Prove2me | solution 1 for Noba2021.Bridges.controlSlopeConsequences
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:25:03.969588+00:00
-- url     : https://prove2.me/submissions/587330ca-5ad9-42a8-b604-364e8c272eb3

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (w : ℝ → ℝ) (β : ℝ) (hβ : 0 ≤ β) (h : Slopes w β) :
    (∀ x y, |w x-w y| ≤ β*|x-y|) ∧
    (∀ z l r : ℝ, 0 ≤ l → 0 ≤ r → w (z-l+r)-w z ≤ -l+β*r) ∧
    (∀ z ≥ 0, w 0 ≤ w z) ∧
    (∀ x ≤ 0, w 0+β*x ≤ w x) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    rcases le_total x y with hxy | hyx
    · have hh := h x y hxy
      have hw : w x ≤ w y := by linarith [hh.1]
      rw [abs_of_nonpos (sub_nonpos.mpr hw),abs_of_nonpos (sub_nonpos.mpr hxy)]
      linarith [hh.2]
    · have hh := h y x hyx
      have hw : w y ≤ w x := by linarith [hh.1]
      rw [abs_of_nonneg (sub_nonneg.mpr hw),abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hh.2
  · intro z l r hl hr
    have hh := (h (z-l) z (sub_le_self _ hl)).1
    have hk := (h (z-l) (z-l+r) (le_add_of_nonneg_right hr)).2
    have hkr : w (z-l+r)-w (z-l) ≤ β*r := by
      convert hk using 1 <;> ring
    linarith
  · intro z hz
    linarith [(h 0 z hz).1]
  · intro x hx
    linarith [(h x 0 hx).2]
