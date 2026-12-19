-- Prove2me | Theorems.hex_13.hex_dc.Thm_SocialLearningInefficiency_Main_lemma_6
-- name    : SocialLearningInefficiency.Main.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T18:05:38.380482+00:00
-- url     : https://prove2.me/theorems/13dc47ca-b6e8-59ed-89ac-4bc5ba752ea5
-- title:
--   Lemma 6 — Summable statewise posterior-error tails
-- statement:
--   Suppose F(q)=Θ(q^α), β>α, and η∈(0,1/2), and set c_t=ηt^(-1/β). Under full disclosure,
--   if the private-belief cutoff lies in [c_t,1-c_t] at every history, then both the high-state
--   sum of P_h(π_t<1-c_t) and the low-state sum of P_ℓ(π_t>c_t) are finite.
--
--   Differences from the source:
--   - encoding: The source sums over t≥1. → Lean sums over n≥0 with c_n=η(n+1)^(-1/β), so n represents source time t=n+1; reason: this is a bijective reindexing of both statewise infinite sums.
-- source:
--   arXiv:2602.08812v2, Lemma 6, p. 25 (PDF p. 25)

import Definitions.hex_9f.hex_07.Def_SocialLearningInefficiency_Main_FullDisclosure
import Definitions.hex_a4.hex_de.Def_SocialLearningInefficiency_Main_BeliefUpdates
import Definitions.hex_2b.hex_64.Def_SocialLearningInefficiency_Main_TheoremTwoConstruction
import Definitions.hex_c8.hex_97.Def_SocialLearningInefficiency_Main_SymmetricPrivateBeliefs
import Definitions.hex_d8.hex_d1.Def_SocialLearningInefficiency_Main_TailRegular

noncomputable section

open scoped ENNReal BigOperators

namespace SocialLearningInefficiency.Main

/-- Lemma 6, arXiv:2602.08812v2, p. 25. Both statewise posterior-error sums are retained. -/
theorem lemma_6 {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω) (α β η : ℝ)
    (hcont : ContinuousPrivateCDFs m)
    (hbayes : BayesConsistentPrivateBeliefs m)
    (hsymm : SymmetricPrivateBeliefs m)
    (htail : TailRegular m α) (hβα : α < β) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∀ (p : DisclosurePolicy m) (τ : TransferScheme) (r : Process m p τ),
      FullDisclosure p →
      (∀ n ω, cutoffFloor β η n ≤ realizedCutoff p τ n ω ∧
        realizedCutoff p τ n ω ≤ 1 - cutoffFloor β η n) →
      (∑' n : ℕ, m.highLaw {ω | p.plannerBelief n ω < 1 - cutoffFloor β η n}) < ⊤ ∧
        (∑' n : ℕ, m.lowLaw {ω | p.plannerBelief n ω > cutoffFloor β η n}) < ⊤ := by sorry

end SocialLearningInefficiency.Main
