-- Prove2me | Theorems.hex_3e.hex_58.Thm_BeyondLowerQuota_corollary_15_jnq_swaps_terminate
-- name    : BeyondLowerQuota.corollary_15_jnq_swaps_terminate
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:07:37.903405+00:00
-- url     : https://prove2.me/theorems/3e58cff7-0347-58c5-b397-916fbe49c824
-- title:
--   Corollary 15 — there are no infinite sequences of JNQ swaps
-- statement:
--   In every instance there is no infinite sequence $W_0,W_1,\dots$ of sets of candidates in which each $W_{t+1}$ arises from $W_t$ by a JNQ swap (replacing $c$ by $d$ where $c$, $d$ and some non-empty $N'\subseteq N(d)$ witness a JNQ violation of $W_t$).
--
--   Differences from the source:
--   - reading: JNQ swaps (named, not defined: "analogously to JUQ swaps") → replace c ∈ W by d ∉ W for a JNQ witness (c, d, N′); reason: the analogue of the JUQ swap of §3.3
--   - generalization: sequences of swaps starting from a committee (|W_0| ≤ k) → sequences starting from any W_0 ⊆ C; reason: the SLAV-score argument of Theorem 13 does not use |W| ≤ k; swaps preserve size, so it specializes to committees
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, Corollary 15, printed p. 15 (PDF p. 16), proof PDF p. 26

import Mathlib
import Definitions.hex_2e.hex_05.Def_BeyondLowerQuota_QuotaAxioms

namespace BeyondLowerQuota

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- **Corollary 15** (arXiv:2606.19968v1, printed p. 15, PDF p. 16; proof PDF p. 26). There are no
infinite sequences of JNQ swaps: in every instance there is no sequence `W_0, W_1, …` in which each
`W_{t+1}` arises from `W_t` by replacing a candidate `c` with a candidate `d` where `c`, `d` and
some `N' ⊆ N(d)` witness a JNQ violation of `W_t`. -/
theorem corollary_15_jnq_swaps_terminate (E : Election V C) :
    ¬ ∃ Ws : ℕ → Finset C, ∀ t, E.JNQSwap (Ws t) (Ws (t + 1)) := by sorry

end BeyondLowerQuota
