-- Prove2me | Theorems.hex_0b.hex_90.Thm_Helfgott_etaStar_core2_MDE_bound_v3_book
-- name    : Helfgott.etaStar_core2_MDE_bound_v3_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T23:58:23.568404+00:00
-- url     : https://prove2.me/theorems/0b9083d1-9611-56cd-b65a-21d204add001
-- title:
--   Base-gap numerical bounds from first-order Fourier decay
-- statement:
--   ### Numerical bounds using first-order Fourier decay
--
--   Let $y\ge10^{25}$, $1\le q\le300000$, and $600000/(49q)\le|\delta|$. Assume the near-minimality condition $K\le3\log y+2$ and the first-order estimate
--   $$\|\widehat\eta(-\delta)\|\le\frac1{|\delta|}.$$
--   Then the principal-character term satisfies $\|M\|/\varphi(q)\le0.01125y$, where $M=\widehat\eta(-\delta)y$, and the remaining non-coprime and error quantities obey exactly the same bounds as in `etaStar_core2_MDE_bound_v2_book`.
--
--   Indeed, the lower bound on $|\delta|$ gives
--   $$\frac{\|M\|}{\varphi(q)y}\le\frac{49}{600000}\frac q{\varphi(q)}
--   \le\frac{49}{600000}\frac{1001}{192}<0.01125.$$
--   The other inequalities are elementary consequences of $\log q\le19$, $\log y\le2\sqrt y$, $\sqrt y\ge3.16\cdot10^{12}$, and $y\ge10^{25}$.
--
--   This version replaces the sharper second-order Fourier input by the proved first-order bound `norm_fourier_etaU_le_first_book`.
-- source:
--   Helfgott ternary Goldbach base-gap numerics; first-order Fourier simplification

import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
open MeasureTheory FourierTransform
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt

namespace Helfgott

theorem etaStar_core2_MDE_bound_v3_book {y : ℝ} (hy : (1e25 : ℝ) ≤ y) {q K : ℕ} (hq : 1 ≤ q)
    (hqle : (q : ℝ) ≤ 300000) (hK : y ^ 2 ≤ 2 ^ K) {δ : ℝ}
    (hδ : (600000 : ℝ) / (49 * (q : ℝ)) ≤ |δ|)
    (hKupper : (K : ℝ) ≤ 3 * Real.log y + 2)
    (hF : ‖𝓕 (fun u => (etaU u : ℂ)) (-δ)‖ ≤ 1 / |δ|) :
    (‖𝓕 (fun u => (etaU u : ℂ)) (-δ) * (y : ℂ)‖ / q.totient ≤ 0.01125 * y) ∧
    (6.2 * K * Real.log q + 1 ≤ 2e-9 * y) ∧
    (0 ≤ 6.2 * K * Real.log q + 1) ∧
    ((1e-17 + 4.7e6 / Real.sqrt y) * y ≤ (1.4874e-6 + 1e-17) * y) ∧
    (0 ≤ (1e-17 + 4.7e6 / Real.sqrt y) * y) := by sorry

end Helfgott
