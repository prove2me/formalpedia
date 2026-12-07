-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.lampertiReverse_ae
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T03:03:29.270481+00:00
-- url     : https://prove2.me/submissions/cf14a928-2773-4099-a5f8-e06b471acac5

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

/-- F3 (Block F): `lampertiReverse` agrees a.e. between `Y'` and `Y`.
Hypothesis (explicit, per CONVENTIONS.md): `hE` (the Block E statement).
Pointwise step (no measure theory inside): off `N_x` the paths agree at ALL
times, so the occupation integrals agree (same integrand), the `sInf`
inverse clock agrees (same function), and the final evaluation agrees. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (Y Y' : Kyprianou.Ch10.CSBPRaw Ω)
    (hE : ∀ x : Kyprianou.Ch10.Time,
      ∃ N : Set Ω, MeasurableSet N ∧ Y.law x N = 0 ∧
        {ω | ∃ t : Kyprianou.Ch10.Time, Y'.process t ω ≠ Y.process t ω} ⊆ N)
    (x : Kyprianou.Ch10.Time) :
    ∀ᵐ ω ∂ Y.law x, ∀ t : Kyprianou.Ch10.Time,
      Kyprianou.Ch10.lampertiReverse Y' ω t =
        Kyprianou.Ch10.lampertiReverse Y ω t := by
  obtain ⟨N, hNmeas, hN0, hNsub⟩ := hE x
  refine MeasureTheory.mem_ae_iff.mpr ?_
  rw [Set.compl_setOf]
  apply MeasureTheory.measure_mono_null _ hN0
  intro ω hω
  by_contra hωN
  apply hω
  have hpath : ∀ s : Kyprianou.Ch10.Time, Y'.process s ω = Y.process s ω := by
    intro s
    by_contra hcon
    exact hωN (hNsub ⟨s, hcon⟩)
  have hocc : Kyprianou.Ch10.Clock.occupation Y'.process ω =
      Kyprianou.Ch10.Clock.occupation Y.process ω := by
    funext u
    show (∫⁻ s in Set.Icc (0 : ℝ) (u : ℝ),
        Y'.process (Real.toNNReal s) ω ∂ (volume : Measure ℝ)) =
      ∫⁻ s in Set.Icc (0 : ℝ) (u : ℝ),
        Y.process (Real.toNNReal s) ω ∂ (volume : Measure ℝ)
    exact MeasureTheory.setLIntegral_congr_fun measurableSet_Icc
      (fun s _ => hpath (Real.toNNReal s))
  intro t
  show Kyprianou.Ch10.lampertiReverse Y' ω t =
    Kyprianou.Ch10.lampertiReverse Y ω t
  unfold Kyprianou.Ch10.lampertiReverse
  simp only [hocc, hpath]
