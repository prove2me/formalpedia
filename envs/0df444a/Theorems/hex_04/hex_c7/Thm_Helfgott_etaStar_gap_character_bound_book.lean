-- Prove2me | Theorems.hex_04.hex_c7.Thm_Helfgott_etaStar_gap_character_bound_book
-- name    : Helfgott.etaStar_gap_character_bound_book
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-08T12:46:49.793413+00:00
-- url     : https://prove2.me/theorems/04c7da37-0270-5020-b65a-79046192dd83
-- title:
--   Base gap, character-sum core: $\|S_{\eta_*}(\alpha,x)\|≤ 0.0121\,x/49$ near $a/q$
-- statement:
--   ## Base gap: the character-sum core
--
--   Let $x\ge 49\cdot 10^{25}$, $y=x/49$, and let $q\le 300000$, $a\in\mathbb Z$ with $(a,q)=1$. Suppose $\alpha$ is near $a/q$ in the sense that, with $\delta$ defined by
--   $$\alpha=\frac aq+\frac{\delta}{y}\pmod 1,$$
--   one has $|\delta|<8\cdot150000/q=4\cdot300000/q$. Then
--   $$\bigl\|S_{\eta_*}(\alpha,x)\bigr\|\;\le\;0.0121\,y .$$
--
--   This is the analytic heart of the base gap (Helfgott, Corollary 7.1.3): the sum over $n$ is split according to $\gcd(n,q)$. The non-coprime part is estimated by the compactly supported von Mangoldt mass bound, while the coprime part is expanded over Dirichlet characters mod $q$; Bombieri's identity turns $\sum_b \psi(b)S(b/q+\beta)$ into a Gauss sum times $S_\psi(\beta)$, and Corollary 7.1.3 bounds each twisted sum by $10^{-17}+4.7\cdot10^6/(\sqrt q\sqrt y)$ per unit of $y$. The triangle inequality over the at most $300000$ residue classes, together with $q\le 300000$ and $y\ge 10^{25}$, yields the uniform constant $0.0121$.
--
--   In the present statement the geometric production of $q,a$ and of the displacement bound is separated into the companion lemma `etaStar_gap_point_book`; the content here is the character-sum estimate itself.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/BaseGap2.lean` (`norm_S_etaStar_le_gap`, using `norm_expTsum_le_of_chars` and `sum_noncoprime_le`), `TernaryGoldbach/MinorArcs/BaseGap.lean` (`norm_expTsum_le_of_chars`), and `TernaryGoldbach/MinorArcs/PartIICited.lean` (`cor_7_1_3`).
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/BaseGap2.lean norm_S_etaStar_le_gap (character-sum core), BaseGap.lean norm_expTsum_le_of_chars, PartIICited.lean cor_7_1_3 (Helfgott Corollary 7.1.3)

import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory
open scoped BigOperators Classical

namespace Helfgott

theorem etaStar_gap_character_bound_book (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (q : ℕ) (a : ℤ) (hq : 1 ≤ q) (hqle : (q : ℝ) ≤ 300000)
    (hcop : IsCoprime a (q : ℤ)) (α : AddCircle (1 : ℝ))
    (hδ : dist α (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) * (x / 49) < 8 * 150000 / (q : ℝ)) :
    ‖coordinatedExpSum etaStar x α‖ ≤ 0.0121 * (x / 49) := by sorry

end Helfgott
