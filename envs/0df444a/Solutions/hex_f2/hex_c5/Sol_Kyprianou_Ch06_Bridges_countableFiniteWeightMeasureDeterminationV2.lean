-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.countableFiniteWeightMeasureDeterminationV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:57:23.358129+00:00
-- url     : https://prove2.me/submissions/fdcb1320-f765-4d1d-bc1c-c6cafa31bb8f

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal NNReal
set_option autoImplicit false
/-- Countably many positive finite weights detect measures outside a common null set. -/
theorem solution {A : Type} [MeasurableSpace A] (M N : Measure A)
    (w : Nat → A → ENNReal) (hw : ∀ n, Measurable (w n))
    (hfin : ∀ n x, w n x ≠ ⊤)
    (hM : M {x | ∀ n, w n x = 0} = 0)
    (hN : N {x | ∀ n, w n x = 0} = 0)
    (heq : ∀ n, M.withDensity (w n) = N.withDensity (w n)) : M = N := by
  let S (n : Nat) : Set A := {x | w n x ≠ 0}
  have hS (n : Nat) : MeasurableSet (S n) :=
    (measurableSet_eq_fun (hw n) measurable_const).compl
  have hrest (n : Nat) : M.restrict (S n) = N.restrict (S n) := by
    have h := congrArg (fun m : Measure A => m.restrict (S n)) (heq n)
    rw [restrict_withDensity (hS n),restrict_withDensity (hS n)] at h
    have hm : ∀ᵐ x ∂M.restrict (S n), w n x ≠ 0 := ae_restrict_mem (hS n)
    have hn : ∀ᵐ x ∂N.restrict (S n), w n x ≠ 0 := ae_restrict_mem (hS n)
    calc
      _ = ((M.restrict (S n)).withDensity (w n)).withDensity (fun x => (w n x)⁻¹) :=
        (withDensity_inv_same (hw n) hm (Eventually.of_forall (hfin n))).symm
      _ = ((N.restrict (S n)).withDensity (w n)).withDensity (fun x => (w n x)⁻¹) :=
        congrArg (fun m : Measure A => m.withDensity (fun x => (w n x)⁻¹)) h
      _ = _ := withDensity_inv_same (hw n) hn (Eventually.of_forall (hfin n))
  have hd (n : Nat) : M.restrict (disjointed S n) = N.restrict (disjointed S n) := by
    have h := congrArg (fun m : Measure A => m.restrict (disjointed S n)) (hrest n)
    rw [Measure.restrict_restrict (MeasurableSet.disjointed hS n),
        Measure.restrict_restrict (MeasurableSet.disjointed hS n),
        inter_eq_left.mpr (disjointed_subset S n)] at h
    exact h
  have hU : M.restrict (⋃ n, S n) = N.restrict (⋃ n, S n) := by
    rw [← iUnion_disjointed (f := S), Measure.restrict_iUnion (disjoint_disjointed S)
      (MeasurableSet.disjointed hS), Measure.restrict_iUnion (disjoint_disjointed S)
      (MeasurableSet.disjointed hS)]
    exact Measure.sum_congr hd
  have hc : (⋃ n, S n)ᶜ = {x | ∀ n, w n x = 0} := by
    ext x
    simp [S]
  have hMr : M.restrict (⋃ n, S n) = M := by
    have h := Measure.restrict_add_restrict_compl (μ := M) (MeasurableSet.iUnion hS)
    rw [hc, Measure.restrict_eq_zero.mpr hM, add_zero] at h
    exact h
  have hNr : N.restrict (⋃ n, S n) = N := by
    have h := Measure.restrict_add_restrict_compl (μ := N) (MeasurableSet.iUnion hS)
    rw [hc, Measure.restrict_eq_zero.mpr hN, add_zero] at h
    exact h
  rw [hMr,hNr] at hU
  exact hU
