-- Prove2me | Theorems.hex_07.hex_7c.Thm_BeyondLowerQuota_lemma_10_uqer_ejr_plus_invariant
-- name    : BeyondLowerQuota.lemma_10_uqer_ejr_plus_invariant
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:19.928401+00:00
-- url     : https://prove2.me/theorems/077ced3a-7c1a-5c41-a981-5183adcbe8fe
-- title:
--   Lemma 10 — every intermediate set of UQER satisfies EJR+
-- statement:
--   For every run $W_0=C,W_1,\dots,W_{j^*}$ of UQER (any tie-breaking), every intermediate set $W_j$, $j\le j^*$, satisfies EJR+ (quotas use the target size $k$).
--
--   Differences from the source:
--   - encoding: the execution of the rule with ties broken arbitrarily → every run (sequence of sets related by the rule's step relation); reason: covers every tie-breaking, as the paper's rule does
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, Lemma 10, printed p. 13 (PDF p. 14), proof PDF p. 25

import Mathlib
import Definitions.hex_f9.hex_89.Def_BeyondLowerQuota_EliminationRules

namespace BeyondLowerQuota

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- **Lemma 10** (arXiv:2606.19968v1, printed p. 13, PDF p. 14; proof PDF p. 25). Every intermediate
set of candidates `{W_0, W_1, …, W_{j*}}` produced during the execution of UQER satisfies EJR+
(for every run, i.e. every way of breaking ties). -/
theorem lemma_10_uqer_ejr_plus_invariant (E : Election V C) (Ws : ℕ → Finset C) (jstar : ℕ)
    (hrun : E.IsUQERRun Ws jstar) : ∀ j ≤ jstar, E.EJRPlus (Ws j) := by sorry

end BeyondLowerQuota
