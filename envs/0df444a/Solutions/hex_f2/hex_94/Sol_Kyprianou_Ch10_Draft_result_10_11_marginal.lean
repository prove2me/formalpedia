-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.result_10_11_marginal
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T05:25:41.396789+00:00
-- url     : https://prove2.me/submissions/891095f0-8aee-4db3-9d03-670fdcfbee6b

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Theorems.hex_4d.hex_7c.Thm_Kyprianou_Ch10_Draft_result_10_11
import Theorems.hex_31.hex_43.Thm_Kyprianou_Ch10_Draft_guard_lemma10_11_published_implies_marginal

set_option autoImplicit false
open scoped NNReal ENNReal

/-- The marginal form of the Chapter 10 Lemma 10.11 obligation demanded by the card
`Kyprianou.Ch10.Draft.result_10_11_marginal`
(`f29473fa-4fe8-541a-8812-6aaacbdc6beb`).

The published Lemma 10.11 source type
`Kyprianou.Ch10.StageDConditioning.lemma10_11_source_type`
(`local/Definitions/Def_Kyprianou_Ch10_Core03.lean:37-53`) concludes
`(C.tilted Set.univ = 1 ↔ CriticalMechanism) ∧ (Subcritical → C.tilted Set.univ < 1)`
for a candidate law `C`; the demanded card replaces the candidate-law tilt by the
explicit Lévy-density integral `∫⁻ ω in Set.univ, levyDensity X x t ω ∂ X.law x`
and quantifies it over the observation time `t`.

The one-token bridge is the Proved card
`Kyprianou.Ch10.Draft.guard_lemma10_11_published_implies_marginal`
(`31433179-c56f-5fcc-88a7-d2136966b012`, platform module
`Theorems.Thm_Kyprianou_Ch10_Draft_guard_lemma10_11_published_implies_marginal`), whose
statement is exactly the card's proposition with the single extra hypothesis
`Kyprianou.Ch10.StageDConditioning.lemma10_11_source_type X T`.

That extra hypothesis is discharged by the Proved card
`Kyprianou.Ch10.Draft.result_10_11` (`4d7c320a-58d5-47ff-8448-1f07f4fe51d5`, platform
module `Theorems.Thm_Kyprianou_Ch10_Draft_result_10_11`), whose statement
`Kyprianou.Ch10.StageD1Certificates.certLemma10_11` is
`∀ Ω m X T, lemma10_11_source_type X T`.

No new mathematics: the file is a composition of two Proved platform cards, and
both live in the original definition chain, which is this card's own layer. -/
theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω) (T : Kyprianou.Ch10.Mechanism.Parameters),
        Kyprianou.Ch10.Levy.HasLevyLaw X →
        Kyprianou.Ch10.HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Kyprianou.Ch10.Mass)) T →
        T.killing = 0 →
        (∃ slope : EReal, Kyprianou.Ch10.HasRightSlope (Kyprianou.Ch10.Mechanism.psi T) slope ∧ 0 ≤ slope) →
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
  intro Ω m
  letI : MeasurableSpace Ω := m
  intro X T hLaw hExp hKill hSlope x hx C hOrig hTilt
  exact Kyprianou.Ch10.Draft.guard_lemma10_11_published_implies_marginal Ω m X T
    hLaw hExp hKill hSlope (Kyprianou.Ch10.Draft.result_10_11 Ω m X T) x hx C hOrig hTilt
