-- Prove2me | Theorems.hex_1d.hex_9b.Thm_MixedEFM_lemma_A_1
-- name    : MixedEFM.lemma_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:03:06.681009+00:00
-- url     : https://prove2.me/theorems/1d9be1f3-444d-5e0d-be86-532dd947e574
-- title:
--   Lemma A.1 — one alternating-path bound
-- statement:
--   Let $1\le k<n$, let matchings injectively assign all $k$ meta-chores to agents, and let $\widehat w$ differ from $w$ only at one meta-chore. For non-negative $v$, any matching $F$, and distinct matched agents $i,j$, the inequality $\operatorname{val}_{\widehat w}(F)+v_i+v_j\le V(\widehat w,v)+V(w,v)-\operatorname{OPT}(w)$ holds.
--
--   Differences from the source:
--   - encoding: a matching covering all meta-chores → an injective recipient map from `Fin k` to the finite agent type; reason: equivalent representation under the appendix convention.
-- source:
--   arXiv:2511.04891v2, Lemma A.1, p. 33

import Definitions.hex_36.hex_54.Def_MixedEFM_Algorithm7Output

namespace MixedEFM

/-- Lemma A.1, the one-alternating-path bound (arXiv:2511.04891v2, p.33). -/
theorem lemma_A_1 {Agent : Type} [Fintype Agent] [Nonempty Agent] [DecidableEq Agent]
    {k : ℕ} (w what : Agent → Fin k → ℝ) (q0 : Fin k) (v : Agent → ℝ)
    (F : CoverMatching k Agent) (i j : Agent)
    (hk : 1 ≤ k) (hkn : k < Fintype.card Agent)
    (hweights : ∀ a q, q ≠ q0 → what a q = w a q)
    (hv : ∀ a, 0 ≤ v a) (hij : i ≠ j)
    (hi : ∃ q, F.recipient q = i) (hj : ∃ q, F.recipient q = j) :
    matchingValue what F + v i + v j ≤ V what v + V w v - OPT w := by sorry

end MixedEFM
