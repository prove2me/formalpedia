-- Prove2me | Theorems.hex_3c.hex_2d.Thm_Helfgott_etaStar_char_core_book
-- name    : Helfgott.etaStar_char_core_book
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-08T14:24:36.609497+00:00
-- url     : https://prove2.me/theorems/3c2d8467-50c6-5720-8e1a-17d2c2655076
-- title:
--   Character-sum core: $\|S_{\eta_*}(\alpha,x)\|\le 0.0121\,y$ from two-sided $|\delta|$ control (AddCircle form)
-- statement:
--   ## Character-sum core of the base gap (AddCircle normalisation)
--
--   Let $x\ge49\cdot10^{25}$, $y=x/49$, $1\le q\le3\cdot10^5$, $(a,q)=1$, and let $\beta\in\mathbb R$, $\delta\in\mathbb R$ be such that
--   $$\frac{\delta}{y}\;=\;\alpha-\frac aq\quad\text{in } \mathbb R/\mathbb Z,\qquad \frac{600000}{49\,q}\le|\delta|<\frac{8\cdot150000}{q}.$$
--   Then, with $c_n=\Lambda(n)\,\eta(n/y)$ and $\eta(u)=\int_0^\infty\eta_2(u/w)\varphi(w)\,dw/w$,
--   $$\Bigl\|\sum_{n\ge1}c_n\,e(n\alpha)\Bigr\|\;\le\;0.0121\,y.$$
--
--   This is the complete analytic core of the base gap. Its proof combines:
--
--   - `sum_noncoprime_le_book`: the non-coprime part contributes $\le6.2K\log q+1$ ($D$, with $K=84$).
--   - `norm_expTsum_le_of_chars_book`: the character-expansion bound $D+\|M\|/\varphi(q)+\sqrt q\,(E+D)$.
--   - `cor_7_1_3_book` (Helfgott, Cor.\,7.1.3, via Platt GRH): the twisted character sums $E\le(10^{-17}+4.7\cdot10^6/(\sqrt q\sqrt y))\,y$.
--   - `norm_fourier_etaU_le_book` and the totient lower bound: the principal-character term $\|M\|/\varphi(q)\le0.01125\,y$.
--   - the final numerical assembly to the constant $0.0121$.
--
--   This node packages the full argument into one statement. The upper bound $|\delta|<8\cdot150000/q$ feeds the principal-character term; the lower bound $|\delta|\ge600000/(49q)$ suppresses it (via $|\hat\eta(-\delta)|\le c_0\sqrt{\pi/2}/(2\pi\delta)^2$) and is the reason the base gap works.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/BaseGap2.lean` `norm_S_etaStar_le_gap` (lines 233–401), together with `BaseGap.lean` `norm_expTsum_le_of_chars`, `Bombieri.lean`, `PartIICited.lean`, `EtaU.lean`, `SupNorms.lean`; AddCircle transport.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/BaseGap2.lean norm_S_etaStar_le_gap (AddCircle transport)

import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
import Definitions.hex_71.hex_3f.Def_Helfgott_coprimePart
import Definitions.hex_a9.hex_9b.Def_Helfgott_Schar
open MeasureTheory FourierTransform
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt

namespace Helfgott

theorem etaStar_char_core_book (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x) (y : ℝ)
    (hy : y = x / 49)
    (q : ℕ) (a : ℤ) (hq : 1 ≤ q) (hqle : (q : ℝ) ≤ 300000)
    (hcop : IsCoprime a (q : ℤ)) (α : AddCircle (1 : ℝ)) (β : ℝ) (δ : ℝ)
    (hδδ : ((δ / y : ℝ) : AddCircle (1 : ℝ)) = (α - (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ))))
    (hδlo : (600000 : ℝ) / (49 * (q : ℝ)) ≤ |δ|)
    (hδhi : |δ| < 8 * 150000 / (q : ℝ)) :
    ‖expSum (fun n => ((ArithmeticFunction.vonMangoldt n * etaU (n / y) : ℝ) : ℂ))
      (α : AddCircle (1 : ℝ))‖ ≤ 0.0121 * y := by sorry

end Helfgott
