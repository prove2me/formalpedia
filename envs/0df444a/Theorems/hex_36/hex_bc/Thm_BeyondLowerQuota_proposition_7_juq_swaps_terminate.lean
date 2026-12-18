-- Prove2me | Theorems.hex_36.hex_bc.Thm_BeyondLowerQuota_proposition_7_juq_swaps_terminate
-- name    : BeyondLowerQuota.proposition_7_juq_swaps_terminate
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:07:42.270907+00:00
-- url     : https://prove2.me/theorems/36bcd8de-4ba5-5739-bba9-b7b31ffb04ae
-- title:
--   Proposition 7 — there are no infinite sequences of JUQ swaps
-- statement:
--   In every instance there is no infinite sequence $W_0,W_1,W_2,\dots$ of sets of candidates in which each $W_{t+1}$ arises from $W_t$ by a JUQ swap (replacing $c$ by $d$ where $c$, $d$ and some nonempty $N'\subseteq N(d)$ witness a JUQ violation of $W_t$).
--
--   Differences from the source:
--   - generalization: sequences of JUQ swaps starting from a committee (|W_0| ≤ k) → sequences starting from any W_0 ⊆ C; reason: the potential argument of the proof (Theorem 5 and PDF p. 25) does not use |W| ≤ k; swaps preserve size, so it specializes to committees
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, Proposition 7, printed p. 11 (PDF p. 12), proof PDF p. 25

import Mathlib
import Definitions.hex_2e.hex_05.Def_BeyondLowerQuota_QuotaAxioms

namespace BeyondLowerQuota

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- **Proposition 7** (arXiv:2606.19968v1, printed p. 11, PDF p. 12; proof PDF p. 25). There are no
infinite sequences of JUQ swaps: in every instance there is no sequence `W_0, W_1, …` in which
each `W_{t+1}` arises from `W_t` by a JUQ swap. -/
theorem proposition_7_juq_swaps_terminate (E : Election V C) :
    ¬ ∃ Ws : ℕ → Finset C, ∀ t, E.JUQSwap (Ws t) (Ws (t + 1)) := by sorry

end BeyondLowerQuota
