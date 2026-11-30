-- Prove2me | solution 1 for AutomaticSelfReduction.Lifting.algorithm_pad
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:50:42.736863+00:00
-- url     : https://prove2.me/submissions/a3aee8ba-0c7b-4fe1-9546-6c86794ce53d

import Definitions.hex_b3.hex_49.Def_AutomaticSelfReduction_Lifting_Local
open MeasureTheory AutomaticSelfReduction.Lifting
theorem solution {S : Type} [MeasurableSpace S] {L : Type} {Δ δ T : ℕ}
    (A : Algorithm S L Δ δ T) :
    ∃ A' : Algorithm S L Δ δ (T + 1),
      (∀ P : Problem L Δ δ, A.WhiteValid P → A'.WhiteValid P) ∧
      ∀ {n : ℕ} (G : Instance n Δ δ) (ω : Rand S G), output A' G ω = output A G ω := by
  refine ⟨⟨fun s x => A.rule s (x : State Δ δ T × (Fin Δ → Fin δ × State δ Δ T)).1, ?_⟩, ?_, ?_⟩
  · intro i ℓ
    have hm : Measurable (fun z : S × State Δ δ (T + 1) =>
        ((z.1, (z.2 : State Δ δ T × (Fin Δ → Fin δ × State δ Δ T)).1) : S × State Δ δ T)) := by
      exact measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    exact hm (A.measurable_rule i ℓ)
  · intro P h s x
    exact h s _
  · intro n G ω
    rfl
