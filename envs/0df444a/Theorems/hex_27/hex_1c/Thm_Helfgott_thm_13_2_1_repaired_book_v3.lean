-- Prove2me | Theorems.hex_27.hex_1c.Thm_Helfgott_thm_13_2_1_repaired_book_v3
-- name    : Helfgott.thm_13_2_1_repaired_book_v3
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-07T16:05:17.216122+00:00
-- url     : https://prove2.me/theorems/271cb9c5-efcf-57b3-a53c-94aed681ac61
-- title:
--   Repaired Theorem 13.2.1 (book normalisation, v3: self-contained statement)
-- statement:
--   Theorem 13.2.1 of Helfgott, repaired, in book normalisation and with its helper objects moved to a
--   definition module so that the statement is importable. Let $a$ be supported on primes $> \sqrt{x}$
--   and $\ell^1$, let $10^5 \leq r_0 \leq r_1$ with $(20000 r_1)^2 \leq x/784$ and
--   $2r_1 \leq (2\sqrt{x/784})^{0.6}$, and let $g$ be non-increasing with $g(r_1) \geq 0$, satisfying
--   $|S_{\eta_*}(\alpha,x)| \leq g(r_0)$ off $\mathfrak M_{8,r_0}(x)$ and $|S_{\eta_*}(\alpha,x)| \leq g(n)$
--   off $\mathfrak M_{8,n}(x/\kappa)$ for $r_0 < n \leq r_1$. Then
--   \[ \int_{\mathbb R/\mathbb Z \setminus \mathfrak M_{8,r_0}(x)} \Bigl|\sum_n a_n e(\alpha n)\Bigr|^2 |S_{\eta_*}(\alpha,x)|\, d\alpha
--    \leq g(r_0)\bigl(H(r_0) - I_0\bigr) + \sum_{r_0 < n \leq r_1} g(n)\bigl(H(n) - H(n-1)\bigr), \]
--   with $H(n) = Hl2yBook(x, \sum_n |a_n|^2, r_1, n)$ and $I_0 = \int_{\mathfrak M_{8,r_0}(x)} |\sum_n a_n e(\alpha n)|^2$.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/Thm1321.lean:153 thm_13_2_1_repaired

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_ef.hex_bb.Def_Helfgott_WeightedCounting
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
import Definitions.hex_5a.hex_f2.Def_Helfgott_Thm1321Data
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem thm_13_2_1_repaired_book_v3 (x : ℝ) (hx : 0 < x)
    {a : ℕ → ℂ} (ha : PrimeSupportedBook x a)
    {g : ℕ → ℝ} {r₀ r₁ : ℕ} (h01 : r₀ ≤ r₁) (hr₀ : 1e5 ≤ (r₀ : ℝ))
    (hx1 : (20000 * (r₁ : ℝ)) ^ 2 ≤ x / 784)
    (hρ : 2 * (r₁ : ℝ) ≤ (2 * √(x / 784)) ^ (0.6 : ℝ))
    (hg : ∀ n, r₀ ≤ n → n < r₁ → g (n + 1) ≤ g n) (hg0 : 0 ≤ g r₁)
    (hv₀ : ∀ α ∉ majorArcs 8 r₀ x, ‖coordinatedExpSum etaStar x α‖ ≤ g r₀)
    (hv : ∀ n, r₀ < n → n ≤ r₁ → ∀ α ∉ majorArcs 8 n (x / (κ : ℝ)),
      ‖coordinatedExpSum etaStar x α‖ ≤ g n) :
    (∫ α in (majorArcs 8 r₀ x)ᶜ,
      ‖expSum (fun n => ((a n) : ℂ)) α‖ ^ 2 * ‖coordinatedExpSum etaStar x α‖
        ∂AddCircle.haarAddCircle) ≤
      g r₀ * (Hl2yBook x (∑' n, ‖a n‖ ^ 2) r₁ r₀ -
          ∫ α in majorArcs 8 r₀ x,
            ‖expSum (fun n => ((a n) : ℂ)) α‖ ^ 2 ∂AddCircle.haarAddCircle) +
        ∑ n ∈ Finset.Ioc r₀ r₁, g n * (Hl2yBook x (∑' n, ‖a n‖ ^ 2) r₁ n -
          Hl2yBook x (∑' n, ‖a n‖ ^ 2) r₁ (n - 1)) := by sorry

end Helfgott
