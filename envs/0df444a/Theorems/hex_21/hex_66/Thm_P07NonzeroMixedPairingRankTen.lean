-- Prove2me | Theorems.hex_21.hex_66.Thm_P07NonzeroMixedPairingRankTen
-- name    : P07NonzeroMixedPairingRankTen
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T15:36:42.52792+00:00
-- url     : https://prove2.me/theorems/2166b1d0-2fcd-5aed-9102-945541d32a47
-- title:
--   A nonzero mixed coefficient forces pairing rank at least ten
-- statement:
--   Let $g$ be a four-form over $\mathbb F_2$ on variables $0,\ldots,7$, and let $A=\{0,1,2,3\}$. Let $W$ be indexed by two-element subsets, with $W_{I,J}=g_{I\cup J}$ for disjoint $I,J$, and $0$ otherwise. Suppose $g_{0123}=1$, and every coefficient involving exactly three variables from $A$ is zero. If at least one coefficient involving exactly two variables from $A$ is nonzero, then $\operatorname{rank}(W)\geq10$.
--
--   The assertion is for this normalized four-plus-four model; it does not by itself prove the complete P07 rank spectrum.
-- source:
--   P07 research event P07:v3:20261205T102030Z:01, nonzero (2,2) normal-form case; https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T102030Z.jsonl

import Definitions.hex_d0.hex_4b.Def_P07NormalizedRank10

theorem P07NonzeroMixedPairingRankTen (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (s : Finset (Fin 8)) (hs : s.card = 4)
    (hs2 : (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 2)
    (hg : g s = 1) :
    10 ≤ (P07FourForm.pairing g).rank := by sorry
