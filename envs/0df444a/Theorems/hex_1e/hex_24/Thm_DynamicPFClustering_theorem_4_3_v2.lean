-- Prove2me | Theorems.hex_1e.hex_24.Thm_DynamicPFClustering_theorem_4_3_v2
-- name    : DynamicPFClustering.theorem_4_3_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:26:51.162725+00:00
-- url     : https://prove2.me/theorems/1e245718-cf23-5de2-a6aa-24c96c173c80
-- title:
--   Theorem 4.3 — 20-PF with recourse two under replacements (corrected: more than $k$ agents)
-- statement:
--   Let $k>0$, let the initial population $N$ have more than $k$ agents, so that the threshold $h=\lceil|N|/k\rceil$ is at least $2$, and let the feasible set contain $k$ distinct centers. Every adversarial replacement stream from the initial population is followed by some Recourse2Replacement execution, and every execution is 20-PF initially and after every replacement at the fixed threshold $\lceil|N|/k\rceil$, maintains exactly $k$ distinct feasible centers, removes and adds at most one center in each of the insertion and deletion phases, and hence at most two over the whole replacement.
--
--   Differences from the source:
--   - encoding: the source's nonempty population, positive $k$, and ability to form a $k$-center solution are explicit, and the algorithm is shown to be defined on every replacement stream, which prevents vacuity. Recourse is counted as removals and additions separately, per phase and per round, not by symmetric difference.
--   - correction: any nonempty initial population → an initial population with $|N|>k$ (equivalently $h=\lceil|N|/k\rceil\ge2$); reason: this is a correction of the printed statement. The proof of Lemma 4.4 (p. 12) bounds the number of disjoint groups of size $h$ among the $|N|+1\le hk+1$ agents present after an insertion by $k$, which holds only for $h\ge2$. Counterexample to the printed statement: $k=1$, one agent at $0$, feasible centers $\{0,10\}$, and a replacement by an agent at $10$; after the insertion both singletons are qualified groups with different serving centers, so the algorithm has no center to drop and no execution exists. The paper's theorem does not state $|N|>k$
--
--   **Formalization Note.** This statement supersedes `DynamicPFClustering.theorem_4_3`, which was disproved with $k=1$ and a one-agent population. The added hypothesis is `hlarge : k < N0.card`; the nonemptiness hypothesis is kept although `hlarge` implies it. The statement is open.
-- source:
--   arXiv:2612.10239v1, Theorem 4.3, p. 11 (PDF 11)

import Definitions.hex_8c.hex_ac.Def_DynamicPFClustering_Replacement

set_option autoImplicit false

namespace DynamicPFClustering

/-- Theorem 4.3, arXiv:2612.10239v1, p. 11, corrected to populations with more than `k` agents.

**Correction.** `hlarge : k < N0.card`, i.e. the fixed threshold `h = ⌈|N|/k⌉` is at least `2`.
The pigeonhole step of Lemma 4.4 (p. 12) bounds the number of pairwise disjoint groups of size `h`
among the `|N| + 1 ≤ hk + 1` agents present after the insertion by `k`, which needs `h ≥ 2`. With
`h = 1` (`|N| ≤ k`) the `k + 1` agents can form `k + 1` qualified singletons with `k + 1` distinct
serving centers, so UpdateUnderInsertion has no center to drop and no execution follows the
stream (`k = 1`, `N0 = {a₀}` at `0`, inserted agent at `10`, feasible set `{0, 10}`).
Supersedes `DynamicPFClustering.theorem_4_3`. -/
theorem theorem_4_3_v2 {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]
    (P : Problem Agent X) (k : ℕ) (N0 : Population Agent)
    (hk : 0 < k) (hN0 : N0.Nonempty) (hlarge : k < N0.card)
    (henough : ∃ C : CenterSet X, P.IsCenterSolution C k) :
    (∀ Nseq : ℕ → Population Agent, Nseq 0 = N0 → IsReplacementStream Nseq →
      ∃ run : ReplacementExecution P k, ∀ t, (run.round t).before.population = Nseq t) ∧
    ∀ run : ReplacementExecution P k, (run.round 0).before.population = N0 →
      (P.SatisfiesPF (run.round 0).before.population (run.round 0).before.centers 1 20 run.h) ∧
      ∀ t,
        P.IsCenterSolution (run.round t).after.centers k ∧
        P.SatisfiesPF (run.round t).after.population (run.round t).after.centers 1 20 run.h ∧
        RecourseAtMost 1 (run.round t).before.centers (run.round t).afterInsertion.centers ∧
        RecourseAtMost 1 (run.round t).afterInsertion.centers (run.round t).after.centers ∧
        RecourseAtMost 2 (run.round t).before.centers (run.round t).after.centers := by sorry

end DynamicPFClustering
