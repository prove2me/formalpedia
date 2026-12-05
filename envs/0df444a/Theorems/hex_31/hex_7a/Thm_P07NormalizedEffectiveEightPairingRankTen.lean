-- Prove2me | Theorems.hex_31.hex_7a.Thm_P07NormalizedEffectiveEightPairingRankTen
-- name    : P07NormalizedEffectiveEightPairingRankTen
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T15:38:55.290025+00:00
-- url     : https://prove2.me/theorems/317ab5cb-48c8-5e73-b33a-e9495f91a13c
-- title:
--   Effective eight-dimensional four-forms have pairing rank at least ten in normal form
-- statement:
--   Let $g$ be a four-form over $\mathbb F_2$ on variables $0,\ldots,7$, and let $A=\{0,1,2,3\}$. Let $W$ be indexed by two-element subsets, with $W_{I,J}=g_{I\cup J}$ for disjoint $I,J$, and $0$ otherwise. Suppose $g_{0123}=1$, and every coefficient involving exactly three variables from $A$ is zero. If the contraction map $v\mapsto\iota_v g$ has rank $8$, then $\operatorname{rank}(W)\geq10$.
--
--   The assertion assumes the specified normal form. It does not establish that the form can always be normalized this way, exclude rank $10$, or prove the full P07 multiplication-rank spectrum.
-- source:
--   P07 research event P07:v3:20261205T102030Z:01, normalized lower-bound case; https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T102030Z.jsonl

import Definitions.hex_d0.hex_4b.Def_P07NormalizedRank10

theorem P07NormalizedEffectiveEightPairingRankTen (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (heff : Module.finrank (ZMod 2) (LinearMap.range (P07FourForm.contractionLinear g)) = 8) :
    10 ≤ (P07FourForm.pairing g).rank := by sorry
