-- Prove2me | Theorems.hex_3c.hex_c6.Thm_Prove2MePatternRankUnimodality_rank_dip
-- name    : Prove2MePatternRankUnimodality.rank_dip
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:17:01.150728+00:00
-- url     : https://prove2.me/theorems/3cc6585b-e032-581e-9bad-2a92deef0299
-- title:
--   The explicit interval has the three stated rank counts
-- statement:
--   The pointed layered pattern of composition (1,1,1,2) repeated eight times followed by (1), direct-summed with 1627 copies of the pointed layered pattern of composition (2) repeated 33 times, lies beneath the same pattern with 1628 copies. Relative ranks 44, 45 and 46 of that closed interval have respectively 8,598,793,292,661, 8,598,464,986,146 and 8,599,053,474,845 elements. [Original source](https://doi.org/10.1016/j.jcta.2015.02.009) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/mcnamara-steingrimsson-rank-unimodality/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/mcnamara-steingrimsson-rank-unimodality/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/McNamaraSteingrimssonRankUnimodalityFalse.lean)
-- source:
--   McNamara and Steingrímsson, On the topology of the permutation pattern poset, Conjecture 9.4, https://doi.org/10.1016/j.jcta.2015.02.009

import Definitions.hex_c6.hex_d4.Def_Prove2MePatternRankUnimodality

open Prove2MePatternRankUnimodality

open scoped BigOperators

theorem Prove2MePatternRankUnimodality.rank_dip :
    IsPermutation lowerEndpoint ∧ IsPermutation upperEndpoint ∧
    Pattern lowerEndpoint upperEndpoint ∧
    rankCount lowerEndpoint upperEndpoint 44 = 8598793292661 ∧
    rankCount lowerEndpoint upperEndpoint 45 = 8598464986146 ∧
    rankCount lowerEndpoint upperEndpoint 46 = 8599053474845 := by sorry
