-- Prove2me | Theorems.hex_40.hex_5d.Thm_LefebvreVariations_andrica_maximal_gap_table_mid
-- name    : LefebvreVariations.andrica_maximal_gap_table_mid
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-11-28T15:31:56.965948+00:00
-- url     : https://prove2.me/theorems/405d3b1f-fe3a-57c9-bcae-e700aa81e816
-- title:
--   Lefebvre's variations, No. 325 — maximal-gap table below $4\cdot 10^{18}$
-- statement:
--   This is the part of the first-occurrence maximal-prime-gap table that lies below $4\cdot 10^{18}$. Let $p_0<p_1<\cdots$ be the primes in zero-based indexing. For each of the $61$ pairs $(s,g)$ in the list, $$(155921,86),(360653,96),\ldots,(1425172824437699411,1476),$$
--   and for every $n$ with $p_n<s$, the next prime gap satisfies $p_{n+1}-p_n<g$. In words: below each listed starting prime $s$, no gap between consecutive primes reaches the listed bound $g$. The rows are exactly the 14th through 74th first-occurrence maximal gaps of OEIS A002386/A005250. The range is the one covered by the exhaustive prime-gap computation of Oliveira e Silva, Herzog and Pardi up to $4\cdot10^{18}$.
-- source:
--   Restriction of Prove2Me theorem LefebvreVariations.andrica_maximal_gap_table, rows 14-74. Maximal prime gaps: OEIS A002386 (starting primes) and A005250 (gaps). Exhaustive computation to 4e18: T. Oliveira e Silva, S. Herzog, S. Pardi, Empirical verification of the even Goldbach conjecture and computation of prime gaps up to 4*10^18, Math. Comp. 83 (2014) 2033-2060, https://doi.org/10.1090/S0025-5718-2013-02787-1.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem andrica_maximal_gap_table_mid :
    ∀ r ∈ ([
    (155921, 86),
    (360653, 96),
    (370261, 112),
    (492113, 114),
    (1349533, 118),
    (1357201, 132),
    (2010733, 148),
    (4652353, 154),
    (17051707, 180),
    (20831323, 210),
    (47326693, 220),
    (122164747, 222),
    (189695659, 234),
    (191912783, 248),
    (387096133, 250),
    (436273009, 282),
    (1294268491, 288),
    (1453168141, 292),
    (2300942549, 320),
    (3842610773, 336),
    (4302407359, 354),
    (10726904659, 382),
    (20678048297, 384),
    (22367084959, 394),
    (25056082087, 456),
    (42652618343, 464),
    (127976334671, 468),
    (182226896239, 474),
    (241160624143, 486),
    (297501075799, 490),
    (303371455241, 500),
    (304599508537, 514),
    (416608695821, 516),
    (461690510011, 532),
    (614487453523, 534),
    (738832927927, 540),
    (1346294310749, 582),
    (1408695493609, 588),
    (1968188556461, 602),
    (2614941710599, 652),
    (7177162611713, 674),
    (13829048559701, 716),
    (19581334192423, 766),
    (42842283925351, 778),
    (90874329411493, 804),
    (171231342420521, 806),
    (218209405436543, 906),
    (1189459969825483, 916),
    (1686994940955803, 924),
    (1693182318746371, 1132),
    (43841547845541059, 1184),
    (55350776431903243, 1198),
    (80873624627234849, 1220),
    (203986478517455989, 1224),
    (218034721194214273, 1248),
    (305405826521087869, 1272),
    (352521223451364323, 1328),
    (401429925999153707, 1356),
    (418032645936712127, 1370),
    (804212830686677669, 1442),
    (1425172824437699411, 1476)] : List (ℕ × ℕ)),
      ∀ n : ℕ, Nat.nth Nat.Prime n < r.1 →
        Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < r.2 := by
  sorry

end LefebvreVariations
