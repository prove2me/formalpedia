-- Prove2me | Theorems.hex_40.hex_1e.Thm_DynamicPFClustering_lemma_5_5
-- name    : DynamicPFClustering.lemma_5_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:41.853324+00:00
-- url     : https://prove2.me/theorems/401e0819-3b0c-562d-81b7-e6e62ac9ec28
-- title:
--   Lemma 5.5 — removed groups chain to a selected surviving true center (corrected: beta > 1)
-- statement:
--   Fix a regular cycle and $\beta>1$. Any group present earlier in the cycle, or in its reset collection, that is absent at a later round has a surviving group $G'$ whose true center is selected and whose true center is at distance strictly less than $(1+2/(\beta-1))r_{ball}(G)$.
--
--   Differences from the source:
--   - correction: $\beta>1$ is explicit because the printed bound is undefined at $\beta=1$; only that boundary case is excluded.
--   - encoding: cycle and round intervals are explicit natural-number inequalities.
-- source:
--   arXiv:2612.10239v1, Lemma 5.5, p. 21 (PDF 21)

import Definitions.hex_68.hex_00.Def_DynamicPFClustering_Dynamic

set_option autoImplicit false

namespace DynamicPFClustering

/-- Lemma 5.5, arXiv:2612.10239v1, p. 21. -/
theorem lemma_5_5 {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]
    {P : Problem Agent X} {mode : DynamicMode} {k : ℕ} (run : DynamicExecution P mode k)
    (hbeta : 1 < run.beta) {tStart tEarlier t : ℕ}
    (hstart : run.firstCycle ≤ tStart ∧ (tStart - run.firstCycle) % k = 0)
    (hrange : tStart ≤ tEarlier ∧ tEarlier < t ∧ t < tStart + k)
    (G : Group Agent)
    (hG : G ∈ (run.round tEarlier).after.groups ∨
      G ∈ (run.round tStart).afterReset.resetGroups)
    (hremoved : G ∉ (run.round t).after.groups) :
    ∃ G' ∈ (run.round t).after.groups,
      dist (P.ballCenter G) (P.ballCenter G') <
        (1 + 2 / (run.beta - 1)) * P.ballRadius G ∧
      P.ballCenter G' ∈ (run.round t).after.centers := by sorry

end DynamicPFClustering
