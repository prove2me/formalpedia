-- Prove2me | Theorems.hex_3f.hex_6f.Thm_BeyondLowerQuota_lemma_9_uqer_juq_invariant
-- name    : BeyondLowerQuota.lemma_9_uqer_juq_invariant
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:21.18249+00:00
-- url     : https://prove2.me/theorems/3f6f4f35-0061-5f8b-8030-f1fd78e6a214
-- title:
--   Lemma 9 — every intermediate set of UQER satisfies JUQ
-- statement:
--   For every run $W_0=C,W_1,\dots,W_{j^*}$ of UQER (any tie-breaking), every intermediate set $W_j$, $j\le j^*$, satisfies JUQ.
--
--   Differences from the source:
--   - encoding: the execution of the rule with ties broken arbitrarily → every run (sequence of sets related by the rule's step relation); reason: covers every tie-breaking, as the paper's rule does
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, Lemma 9, printed p. 12 (PDF p. 13)

import Mathlib
import Definitions.hex_f9.hex_89.Def_BeyondLowerQuota_EliminationRules

namespace BeyondLowerQuota

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- **Lemma 9** (arXiv:2606.19968v1, printed p. 12, PDF p. 13). Every intermediate set of candidates
in `{W_0, W_1, …, W_{j*}}` produced during the execution of UQER satisfies JUQ (for every run, i.e.
every way of breaking ties). -/
theorem lemma_9_uqer_juq_invariant (E : Election V C) (Ws : ℕ → Finset C) (jstar : ℕ)
    (hrun : E.IsUQERRun Ws jstar) : ∀ j ≤ jstar, E.JUQ (Ws j) := by sorry

end BeyondLowerQuota
