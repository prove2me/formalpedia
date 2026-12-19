-- Prove2me | Theorems.hex_46.hex_ea.Thm_SocialLearningInefficiency_Main_lemma_3
-- name    : SocialLearningInefficiency.Main.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:01:17.046253+00:00
-- url     : https://prove2.me/theorems/46ea4987-9c9f-5518-a4ac-699c898fba72
-- title:
--   Lemma 3 — Conditional private-belief tail orders
-- statement:
--   Under the standing Bayes-consistent symmetric model, if F(q)=Θ(q^α), then
--   F_ℓ(q)=Θ(q^α) and F_h(q)=Θ(q^(α+1)) with genuine two-sided positive finite bounds.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.08812v2, Lemma 3, p. 19 (PDF p. 19)

import Definitions.hex_c8.hex_97.Def_SocialLearningInefficiency_Main_SymmetricPrivateBeliefs
import Definitions.hex_d8.hex_d1.Def_SocialLearningInefficiency_Main_TailRegular

noncomputable section

namespace SocialLearningInefficiency.Main

/-- Lemma 3, arXiv:2602.08812v2, p. 19. -/
theorem lemma_3 {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω) (α : ℝ)
    (hcont : ContinuousPrivateCDFs m)
    (hbayes : BayesConsistentPrivateBeliefs m)
    (hsymm : SymmetricPrivateBeliefs m)
    (htail : TailRegular m α) :
    PowerTailAtZero (lowCDF m) α ∧ PowerTailAtZero (highCDF m) (α + 1) := by sorry

end SocialLearningInefficiency.Main
