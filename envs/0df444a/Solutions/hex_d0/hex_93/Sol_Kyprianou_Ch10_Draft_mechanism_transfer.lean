-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.mechanism_transfer
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T02:48:32.591339+00:00
-- url     : https://prove2.me/submissions/f044a8a0-d64d-4619-aaf8-8b632846d66e

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

/-- F2 (Block F): the identified mechanism transfers from `Y` to `Y'`, with the
same cumulant `u`. Hypotheses (explicit, per CONVENTIONS.md): `hMech` (R1
hypothesis), `hlaw` (`Y'.law := Y.law`), and `hE` (the Block E statement).
`laplace` is a lintegral of a single coordinate, so `lintegral_congr_ae` off
the fixed-time null set suffices. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (Y Y' : Kyprianou.Ch10.CSBPRaw Ω)
    (T : Kyprianou.Ch10.Mechanism.Parameters)
    (hMech : Kyprianou.Ch10.HasIdentifiedMechanism Y T)
    (hlaw : ∀ x : Kyprianou.Ch10.Time, Y'.law x = Y.law x)
    (hE : ∀ x : Kyprianou.Ch10.Time,
      ∃ N : Set Ω, MeasurableSet N ∧ Y.law x N = 0 ∧
        {ω | ∃ t : Kyprianou.Ch10.Time, Y'.process t ω ≠ Y.process t ω} ⊆ N) :
    Kyprianou.Ch10.HasIdentifiedMechanism Y' T := by
  obtain ⟨u, hODE, hLap⟩ := hMech
  refine ⟨u, hODE, ?_⟩
  intro x t θ
  have ae_eq : ∀ᵐ ω ∂ Y.law x, Y'.process t ω = Y.process t ω := by
    obtain ⟨N, hNmeas, hN0, hNsub⟩ := hE x
    refine MeasureTheory.mem_ae_iff.mpr ?_
    rw [Set.compl_setOf]
    apply MeasureTheory.measure_mono_null _ hN0
    intro ω hω
    exact hNsub ⟨t, hω⟩
  show Kyprianou.Ch10.laplace Y' x t θ =
    Kyprianou.Ch10.expNegMass
      (Real.toNNReal (u (t : ℝ) θ)) (x : Kyprianou.Ch10.Mass)
  show (∫⁻ ω, Kyprianou.Ch10.expNegMass θ (Y'.process t ω) ∂ Y'.law x) =
    Kyprianou.Ch10.expNegMass
      (Real.toNNReal (u (t : ℝ) θ)) (x : Kyprianou.Ch10.Mass)
  rw [hlaw x, ← hLap x t θ]
  show (∫⁻ ω, Kyprianou.Ch10.expNegMass θ (Y'.process t ω) ∂ Y.law x) =
    ∫⁻ ω, Kyprianou.Ch10.expNegMass θ (Y.process t ω) ∂ Y.law x
  exact MeasureTheory.lintegral_congr_ae
    (ae_eq.mono fun ω h => congrArg (Kyprianou.Ch10.expNegMass θ) h)
