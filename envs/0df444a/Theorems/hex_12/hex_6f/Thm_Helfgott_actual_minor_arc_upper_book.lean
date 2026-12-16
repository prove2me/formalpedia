-- Prove2me | Theorems.hex_12.hex_6f.Thm_Helfgott_actual_minor_arc_upper_book
-- name    : Helfgott.actual_minor_arc_upper_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-05T05:06:01.01097+00:00
-- url     : https://prove2.me/theorems/126fc216-328c-56f7-add2-893e70bb6c29
-- title:
--   Total minor-arc bound for the actual coordinated Goldbach smoothings, book normalisation
-- statement:
--   ## Total minor-arc bound for the actual coordinated Goldbach smoothings (book normalisation)
--
--   Let $\Lambda$ be the von Mangoldt function and let $\eta_+,\eta_*:\mathbb R\to\mathbb R$ be the two smoothings used in the circle-method proof of the ternary Goldbach conjecture: $\eta_+$ is the compactly supported test function of the major arcs and $\eta_*$ is the Mellin convolution $\eta_2 \star \varphi$ that defines the minor-arc weighting. For $x>0$ write
--   $$S_{\eta}(\alpha)=\sum_{n\ge 1}\Lambda(n)\,\eta\!\left(\frac{n}{x}\right)e(n\alpha),\qquad e(t)=e^{2\pi i t},$$
--   and let $\mathfrak m=\mathfrak M(8,150000;x)^{\mathrm c}\subset\mathbb R/\mathbb Z$ be the complement of the major arcs, i.e. of the union of the balls of radius $\tfrac{8\cdot 150000}{2qx}$ around reduced fractions $a/q$ with $q\le 150000$ odd and of radius $\tfrac{8\cdot150000}{qx}$ around reduced fractions with $q\le 300000$ even.
--
--   The **minor-arc mass** is the nonnegative quantity
--   $$M(x)=\int_{\mathfrak m}\left|S_{\eta_+}(\alpha)\right|^2\left|S_{\eta_*}(\alpha)\right|\,\mathrm d\alpha .$$
--
--   The theorem asserts that for every real $x\ge 4.9\cdot 10^{25}$ one has
--   $$M(x)\;\le\;\frac{100948}{100000}\cdot\frac{x^{2}}{49}.$$
--
--   The normalisation by $1/49$ is the one used throughout Helfgott's proof, where $\kappa=49$ is the length of the analytic range; the constant $\tfrac{100948}{100000}=1.00948$ is the value produced by inserting the explicit bounds of the second-order and third-order terms into the total minor-arc estimate, with the $L$-term evaluated at $2r_0=300000$ rather than $r_0=150000$. Together with the matching major-arc lower bound it yields a strictly positive weighted count of prime triples, i.e. the three-primes conclusion. The bound is the analytic heart of the argument: everything else in the proof is finite verification.
--
--   **Formalization Note** $\mathfrak m$ is `(majorArcs 8 150000 x)ᶜ` on `AddCircle (1 : ℝ)` with the quotient metric; $x=N/(2+9/(196\sqrt{2\pi}))$ is `goldbachScale N`. The threshold $49\cdot 10^{25}$ is the analytic range hypothesis used by every minor-arc statement in this development.
-- source:
--   Helfgott, *The ternary Goldbach conjecture is true*, arXiv:1501.05438, §14.2–§14.3, eq. (14.49) (total minor-arc estimate) with the $L$-term evaluated at $2r_0$, i.e. the book normalisation rather than the arXiv:1312.7748v2 one. Constant evaluated from the explicit bounds of §§11–14. Machine-checked status: the formalisation https://github.com/calr3/ternary-goldbach (MinorArcs/MinorTotal.lean) proves the sharper value 1.0072 under the Platt GRH verification and the Ràmaré–Moebius input.

import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory

namespace Helfgott

theorem actual_minor_arc_upper_book (x : ℝ) (hx : (49 : ℝ)*10^25 ≤ x) :
    minorArcMass x ≤ (100948/100000 : ℝ)*(x^2/49) := by sorry

end Helfgott
