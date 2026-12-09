-- Prove2me | solution 1 for Noba2021.Bridges.twoSidedExitSplitAtFirstMark
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:41:42.589019+00:00
-- url     : https://prove2.me/submissions/70944acd-141d-4c45-8288-653beb806758

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_5d.hex_ff.Thm_Noba2021_Bridges_twoSidedExitBeforeCutoffAgrees
import Theorems.hex_0c.hex_33.Thm_Noba2021_Bridges_strictExitRestartAtPossibleOvershoot
import Theorems.hex_0e.hex_65.Thm_Noba2021_Bridges_discountAtSumOfTimes
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (Y Z : ℝ≥0 → ℝ) (q a : ℝ) (s : ℝ≥0)
    (hEq : ∀ t<s, Y t=Z t) (hR : ContinuousWithinAt Z (Ici s) s) :
    let U (p : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => p t) a ()
    let D (p : ℝ≥0 → ℝ) := firstBelow (fun t (_ : Unit) => p t) 0 ()
    let V (p : ℝ≥0 → ℝ) := (if U p<D p then disc q (U p) else 0,
                            if D p<U p then disc q (D p) else 0)
    let Z' (t : ℝ≥0) := Z (s+t)
    V Z = (if min (U Y) (D Y)<(s:WithTop ℝ≥0) then V Y else
      (disc q (s:WithTop ℝ≥0)*(V Z').1,disc q (s:WithTop ℝ≥0)*(V Z').2)) := by
  let U (p : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => p t) a ()
  let D (p : ℝ≥0 → ℝ) := firstBelow (fun t (_ : Unit) => p t) 0 ()
  let V (p : ℝ≥0 → ℝ) := (if U p<D p then disc q (U p) else 0,
                          if D p<U p then disc q (D p) else 0)
  let Z' (t : ℝ≥0) := Z (s+t)
  change V Z = (if min (U Y) (D Y)<(s:WithTop ℝ≥0) then V Y else _)
  have he := Noba2021.Bridges.twoSidedExitBeforeCutoffAgrees Y Z a q (s:WithTop ℝ≥0)
    (fun t ht => hEq t (WithTop.coe_lt_coe.mp ht))
  by_cases h : min (U Y) (D Y)<(s:WithTop ℝ≥0)
  · rw [if_pos h]
    exact (Prod.ext (he.2 h).1 (he.2 h).2).symm
  · rw [if_neg h]
    have hZ : (s:WithTop ℝ≥0) ≤ min (U Z) (D Z) :=
      le_of_not_gt (fun hz => h (he.1.mpr hz))
    have hZu : ∀ t : ℝ≥0, 0<t → t<s → Z t≤a := by
      intro t ht hts
      by_contra! hza
      have hh : U Z≤(t:WithTop ℝ≥0) := sInf_le ⟨t,ht,hza,rfl⟩
      exact (WithTop.coe_lt_coe.mpr hts).not_ge ((hZ.trans (min_le_left ..)).trans hh)
    have hZd : ∀ t : ℝ≥0, 0<t → t<s → -Z t≤0 := by
      intro t ht hts
      by_contra! hza
      have hh : D Z≤(t:WithTop ℝ≥0) := sInf_le ⟨t,ht,(neg_pos.mp hza),rfl⟩
      exact (WithTop.coe_lt_coe.mpr hts).not_ge ((hZ.trans (min_le_right ..)).trans hh)
    have hu : U Z=(s:WithTop ℝ≥0)+U Z' :=
      Noba2021.Bridges.strictExitRestartAtPossibleOvershoot Z s a hR hZu
    have H (p : ℝ≥0 → ℝ) : firstAbove (fun t (_ : Unit) => -p t) 0 ()=D p := by
      unfold D firstAbove firstBelow
      simp only [neg_pos]
    have hd : D Z=(s:WithTop ℝ≥0)+D Z' := by
      rw [← H Z,← H Z']
      exact Noba2021.Bridges.strictExitRestartAtPossibleOvershoot (fun t => -Z t) s 0 hR.neg hZd
    have hS (u d : WithTop ℝ≥0) : (s:WithTop ℝ≥0)+u < (s:WithTop ℝ≥0)+d ↔ u<d :=
      WithTop.add_lt_add_iff_left WithTop.coe_ne_top
    change V Z = (disc q (s:WithTop ℝ≥0)*(V Z').1,disc q (s:WithTop ℝ≥0)*(V Z').2)
    apply Prod.ext
    · change (if U Z<D Z then disc q (U Z) else 0) =
        disc q (s:WithTop ℝ≥0)*(if U Z'<D Z' then disc q (U Z') else 0)
      have htest : U Z<D Z ↔ U Z'<D Z' := hu.symm ▸ hd.symm ▸ hS _ _
      by_cases hh : U Z'<D Z'
      · rw [if_pos hh,if_pos (htest.mpr hh),hu,Noba2021.Bridges.discountAtSumOfTimes]
      · rw [if_neg hh,if_neg (fun hz => hh (htest.mp hz)),mul_zero]
    · change (if D Z<U Z then disc q (D Z) else 0) =
        disc q (s:WithTop ℝ≥0)*(if D Z'<U Z' then disc q (D Z') else 0)
      have htest : D Z<U Z ↔ D Z'<U Z' := hu.symm ▸ hd.symm ▸ hS _ _
      by_cases hh : D Z'<U Z'
      · rw [if_pos hh,if_pos (htest.mpr hh),hd,Noba2021.Bridges.discountAtSumOfTimes]
      · rw [if_neg hh,if_neg (fun hz => hh (htest.mp hz)),mul_zero]
