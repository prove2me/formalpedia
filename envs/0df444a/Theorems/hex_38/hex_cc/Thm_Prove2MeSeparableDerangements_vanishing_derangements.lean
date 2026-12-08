-- Prove2me | Theorems.hex_38.hex_cc.Thm_Prove2MeSeparableDerangements_vanishing_derangements
-- name    : Prove2MeSeparableDerangements.vanishing_derangements
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:56:04.951568+00:00
-- url     : https://prove2.me/theorems/38cc60b5-b4d9-5bee-b11e-b50ef175147e
-- title:
--   The proportion of derangements tends to zero
-- statement:
--   As n tends to infinity, the proportion of separable permutations of length n, equivalently permutations avoiding 2413 and 3142, that fix no positions tends to zero. [Original source](https://arxiv.org/html/2608.27583v1#S7) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/separable-derangements-limit/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/separable-derangements-limit/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/separable-derangements-limit/FORMALIZATION.md)
-- source:
--   Dougherty-Bliss–Galván–Polley–Shuster, Enumerating separable derangements, Conjectures 14 and 15, https://arxiv.org/html/2608.27583v1#S7

import Definitions.hex_44.hex_75.Def_Prove2MeSeparableDerangements

open Prove2MeSeparableDerangements

open scoped BigOperators

theorem Prove2MeSeparableDerangements.vanishing_derangements  :
    Filter.Tendsto proportion Filter.atTop (nhds 0) := by sorry
