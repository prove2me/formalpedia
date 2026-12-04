-- Prove2me | Theorems.hex_2d.hex_80.Thm_VHC_YoungControl_pairwise_score_bound
-- name    : VHC.YoungControl.pairwise_score_bound
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T17:11:13.954848+00:00
-- url     : https://prove2.me/theorems/2d80a916-42a0-5cf8-9511-684d684d62f2
-- title:
--   Pairwise support bounds every Young subelectorate
-- statement:
--   In a complete profile, if candidate c is a weak Condorcet winner on a subelectorate, its size is at most twice the number of full-profile ballots ranking c above any fixed distinct registered rival d.
-- source:
--   Supporting pairwise counting lemma for the padding in Fitzsimmons et al., Very Hard Electoral Control Problems, Theorems 9–10, https://arxiv.org/abs/1811.05438.

import Definitions.hex_dc.hex_7d.Def_VHC_Elections
open VHC

theorem VHC.YoungControl.pairwise_score_bound {C : Finset ℕ} {V W : List (List ℕ)} {c d : ℕ}
    (hV : CompleteVotes C V) (hW : W.Sublist V)
    (hw : WeakCondorcet C W c) (hd : d ∈ C) (hne : c ≠ d) :
    W.length ≤ 2 * margin V c d := by sorry
