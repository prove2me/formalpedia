-- Prove2me | Theorems.hex_1f.hex_b6.Thm_Helfgott_etaStar_mellin_decomp_book
-- name    : Helfgott.etaStar_mellin_decomp_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T16:14:47.649495+00:00
-- url     : https://prove2.me/theorems/1fb65fa2-c489-5b06-bbe8-e35776afe998
-- title:
--   Mellin decomposition of the eta-star exponential sum
-- statement:
--   With $\eta_* = \eta_U(49\cdot)$ given by the Mellin convolution $\eta_*(t)=\int_0^\infty \eta_2(t/w)\varphi(w)\,dw/w$ and $\varphi(w)=w^2e^{-w^2/2}$: for every $x>0$ and every $\alpha$ on the circle,
--   $$\|S_{\eta_*}(\alpha,x)\|\ \le\ \int_0^\infty \|S_{\eta_2}(\alpha,w\cdot x/49)\|\,\frac{\varphi(w)}{w}\,dw ,$$
--   where $S_\eta(\alpha,z)=\sum_n \Lambda(n)\eta(n/z)e(n\alpha)$. This is the triangle inequality in (11.9) of the book: the eta-star sum is an average over scales $w$ of the eta-two sums at modulus $w\cdot x/49$, so its size is controlled by integrating the pointwise bounds at all scales. It is the reduction step that turns a level-wise bound for $\eta_2$-sums into a bound for the $\eta_*$ sum.
-- source:
--   calr3/ternary-goldbach, MinorArcs/EtaStar.lean (S_etaStar_eq, norm_S_etaStar_le)

import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaStar_mellin_decomp_book (x : ℝ) (hx : 0 < x) (α : AddCircle (1 : ℝ)) :
    ‖coordinatedExpSum etaStar x α‖
      ≤ ∫ w in Set.Ioi (0 : ℝ), ‖coordinatedExpSum etaTwo (w * (x / 49)) α‖ * (phi w / w) := by sorry

end Helfgott
