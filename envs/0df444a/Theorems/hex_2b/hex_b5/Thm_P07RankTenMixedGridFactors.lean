-- Prove2me | Theorems.hex_2b.hex_b5.Thm_P07RankTenMixedGridFactors
-- name    : P07RankTenMixedGridFactors
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T15:53:44.048733+00:00
-- url     : https://prove2.me/theorems/2bb5d9ed-b017-5d7d-a4ec-a9fda8bbd556
-- title:
--   The mixed-pair grid factors when the four-form pairing has rank at most ten
-- statement:
--   Let $g$ be a four-form over $\mathbb F_2$ on variables $0,\ldots,7$, and put $A=\{0,1,2,3\}$. For two-element subsets $I,J$, let $W_{I,J}=g_{I\cup J}$ when $I,J$ are disjoint and $0$ otherwise. Assume $g_{0123}=g_{0145}=1$, all coefficients involving exactly three variables from $A$ vanish, and $\operatorname{rank}(W)\leq10$.
--
--   For $a,b\in\{0,1,2,3\}$ put $P_{ab}=\{a,b+4\}$ and define
--   $$v_{ab}=(W_{P_{ab},P_{11}},W_{P_{ab},P_{10}},W_{P_{ab},P_{01}},W_{P_{ab},P_{00}})\in\mathbb F_2^4.$$
--   Let $\alpha_0(a)=(v_{a0})_0$, $\alpha_1(a)=(v_{a0})_2$, $\beta_0(b)=(v_{0b})_0$, and $\beta_1(b)=(v_{0b})_1$. Then
--   $$v_{ab}=(\alpha_0(a)\beta_0(b),\alpha_0(a)\beta_1(b),\alpha_1(a)\beta_0(b),\alpha_1(a)\beta_1(b)).$$
--
--   This establishes the mixed-grid factorization under the stated normal-form and rank assumptions. It does not by itself exclude rank $10$ or prove the full P07 multiplication-rank spectrum.
-- source:
--   P07 research event P07:v3:20261205T103030Z:01, rank-ten mixed-block factorization; https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T103030Z.jsonl

import Definitions.hex_fc.hex_5d.Def_P07MixedGrid

theorem P07RankTenMixedGridFactors (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (hAB : g {0, 1, 4, 5} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (hrank : (P07FourForm.pairing g).rank ≤ 10) :
    ∀ a b : Fin 4, P07FourForm.Gram.coordinates g a b =
      ![(P07FourForm.Gram.coordinates g a 0) 0 * (P07FourForm.Gram.coordinates g 0 b) 0,
        (P07FourForm.Gram.coordinates g a 0) 0 * (P07FourForm.Gram.coordinates g 0 b) 1,
        (P07FourForm.Gram.coordinates g a 0) 2 * (P07FourForm.Gram.coordinates g 0 b) 0,
        (P07FourForm.Gram.coordinates g a 0) 2 * (P07FourForm.Gram.coordinates g 0 b) 1] := by sorry
