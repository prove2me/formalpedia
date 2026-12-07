-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.stationary_increments
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T03:39:52.061342+00:00
-- url     : https://prove2.me/submissions/642d43aa-0568-487f-a13e-6a2d6ba0391b

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {X Y : ℝ≥0 → Ω₀ → ℝ}
    (hX : ProbabilityTheory.IsLevyProcess X P)
    (hXmeas : ∀ t, Measurable (X t))
    (hYmeas : ∀ t, Measurable (Y t))
    (hYae : ∀ t, ∀ᵐ ω ∂P, Y t ω = X t ω) :
    ∀ (x : ℝ) (s t : ℝ≥0),
      (P.map fun ω => (ω, x)).map
          (fun p : Ω₀ × ℝ => (p.2 + Y (s + t) p.1) - (p.2 + Y s p.1)) =
        (P.map fun ω => (ω, (0 : ℝ))).map
          (fun p : Ω₀ × ℝ => p.2 + Y t p.1) := by
  intro x s t
  have hΦ : ∀ y : ℝ, Measurable (fun ω : Ω₀ => (ω, y)) :=
    fun y => measurable_id.prodMk measurable_const
  have hg : ∀ a b : ℝ≥0,
      Measurable (fun p : Ω₀ × ℝ => (p.2 + Y a p.1) - (p.2 + Y b p.1)) := by
    intro a b
    exact ((measurable_snd.add ((hYmeas a).comp measurable_fst)).sub
      (measurable_snd.add ((hYmeas b).comp measurable_fst)))
  have hpath : ∀ a : ℝ≥0, Measurable (fun p : Ω₀ × ℝ => p.2 + Y a p.1) :=
    fun a => measurable_snd.add ((hYmeas a).comp measurable_fst)
  -- LHS: the y-shift cancels in the increment, leaving P.map (increment Y s (s+t)).
  have hLHS : (P.map fun ω => (ω, x)).map
        (fun p : Ω₀ × ℝ => (p.2 + Y (s + t) p.1) - (p.2 + Y s p.1))
      = P.map (ProbabilityTheory.increment Y s (s + t)) := by
    rw [Measure.map_map (hg (s + t) s) (hΦ x)]
    congr 1
    funext ω
    simp only [Function.comp_apply, ProbabilityTheory.increment,
      add_sub_add_left_eq_sub]
  -- RHS: the y-shift is 0, leaving P.map (Y t).
  have hRHS : (P.map fun ω => (ω, (0 : ℝ))).map
        (fun p : Ω₀ × ℝ => p.2 + Y t p.1)
      = P.map (Y t) := by
    rw [Measure.map_map (hpath t) (hΦ 0)]
    congr 1
    funext ω
    simp only [Function.comp_apply, zero_add]
  rw [hLHS, hRHS]
  -- Y-increments agree a.e. with X-increments; X has stationary increments; X t =ᵐ Y t.
  have h1 : P.map (ProbabilityTheory.increment Y s (s + t))
      = P.map (ProbabilityTheory.increment X s (s + t)) := by
    apply Measure.map_congr
    filter_upwards [hYae (s + t), hYae s] with ω h1 h2
    simp only [ProbabilityTheory.increment]
    rw [h1, h2]
  have h2 : P.map (ProbabilityTheory.increment X s (s + t)) = P.map (X t) := by
    have hstat := hX.stationary_increments s t
    rw [hstat.map_eq]
    congr 1
    funext ω
    simp only [ProbabilityTheory.increment, hX.start_zero, Pi.zero_apply, sub_zero]
  have h3 : P.map (X t) = P.map (Y t) := by
    apply Measure.map_congr
    filter_upwards [hYae t] with ω h
    exact h.symm
  rw [h1, h2, h3]
