-- Prove2me | Theorems.hex_31.hex_43.Thm_Kyprianou_Ch10_Draft_guard_lemma10_11_published_implies_marginal
-- name    : Kyprianou.Ch10.Draft.guard_lemma10_11_published_implies_marginal
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T05:56:02.448769+00:00
-- url     : https://prove2.me/theorems/31433179-c56f-5fcc-88a7-d2136966b012
-- title:
--   guard lemma10 11 published implies marginal
-- statement:
--   Machine checkable certificate for the Chapter 10 round three audit. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 3 source fidelity and over-constraint audit

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Draft.guard_lemma10_11_published_implies_marginal :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω) (T : Kyprianou.Ch10.Mechanism.Parameters),
        Kyprianou.Ch10.Levy.HasLevyLaw X →
        Kyprianou.Ch10.HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Kyprianou.Ch10.Mass)) T →
        T.killing = 0 →
        (∃ slope : EReal, Kyprianou.Ch10.HasRightSlope (Kyprianou.Ch10.Mechanism.psi T) slope ∧ 0 ≤ slope) →
        Kyprianou.Ch10.StageDConditioning.lemma10_11_source_type X T →
        ∀ (x : Kyprianou.Ch10.Time), 0 < x →
          ∀ (C : Kyprianou.Ch10.Conditioning.CandidateLaw Ω),
            C.original = X.law (x : ℝ) →
            (∀ (t : Kyprianou.Ch10.Time) (A : Set Ω),
              0 < t → @MeasurableSet Ω (C.filtration t) A →
                C.tilted A =
                  ∫⁻ ω in A, Kyprianou.Ch10.StageDConditioning.levyDensity X x t ω ∂ X.law (x : ℝ)) →
            ((∀ (t : Kyprianou.Ch10.Time), 0 < t →
                ((∫⁻ ω in Set.univ, Kyprianou.Ch10.StageDConditioning.levyDensity X x t ω ∂ X.law (x : ℝ)) = 1 ↔
                  Kyprianou.Ch10.CriticalMechanism (Kyprianou.Ch10.Mechanism.psi T))) ∧
             (Kyprianou.Ch10.SubcriticalMechanism (Kyprianou.Ch10.Mechanism.psi T) →
                ∀ (t : Kyprianou.Ch10.Time), 0 < t →
                  (∫⁻ ω in Set.univ, Kyprianou.Ch10.StageDConditioning.levyDensity X x t ω ∂ X.law (x : ℝ)) < 1)) := by
  sorry
