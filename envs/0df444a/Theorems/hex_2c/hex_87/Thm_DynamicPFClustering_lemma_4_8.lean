-- Prove2me | Theorems.hex_2c.hex_87.Thm_DynamicPFClustering_lemma_4_8
-- name    : DynamicPFClustering.lemma_4_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:57.983239+00:00
-- url     : https://prove2.me/theorems/2c8718b8-85e2-594b-af5e-464212132b61
-- title:
--   Lemma 4.8 — every maintained group has a selected center within eight radii
-- statement:
--   For the initialized state and after every replacement round, every maintained group has some currently selected center within eight group radii of its true enclosing center.
--
--   Differences from the source:
--   - encoding: "each $t$" is the initialized state and every post-round state of every execution of Algorithms 2-4; initialization serves each group by $c_{ball}(G)$ as Algorithm 2 prints (the proof's phrase "serv(G) ∈ G" is a slip that does not affect the statement).
-- source:
--   arXiv:2612.10239v1, Lemma 4.8, p. 15 (PDF 15)

import Definitions.hex_8c.hex_ac.Def_DynamicPFClustering_Replacement

set_option autoImplicit false

namespace DynamicPFClustering

/-- Lemma 4.8, arXiv:2612.10239v1, p. 15. -/
theorem lemma_4_8 {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]
    {P : Problem Agent X} {k : ℕ} (run : ReplacementExecution P k) :
    (∀ G, G ∈ (run.round 0).before.groups →
      ∃ c ∈ (run.round 0).before.centers,
        dist (P.ballCenter G) c ≤ 8 * P.ballRadius G) ∧
    ∀ t G, G ∈ (run.round t).after.groups →
      ∃ c ∈ (run.round t).after.centers,
        dist (P.ballCenter G) c ≤ 8 * P.ballRadius G := by sorry

end DynamicPFClustering
