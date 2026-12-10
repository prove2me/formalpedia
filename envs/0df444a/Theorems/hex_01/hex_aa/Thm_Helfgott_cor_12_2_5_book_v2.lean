-- Prove2me | Theorems.hex_01.hex_aa.Thm_Helfgott_cor_12_2_5_book_v2
-- name    : Helfgott.cor_12_2_5_book_v2
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-07T15:04:19.162391+00:00
-- url     : https://prove2.me/theorems/01aae6b3-f774-5f79-a5ed-22f9bbb6e9df
-- title:
--   Major-arc l2 mass bound, Corollary 12.2.5 (book, v2)
-- statement:
--   Corollary 12.2.5 of Helfgott, eq. (12.42), in book normalisation (preamble repaired: no dependence on
--   the broken NumericsCore module). For $a$ supported on primes $> \sqrt{x}$ and $\ell^1$,
--   $Q_0 \geq 10^5$, $\delta_0 \geq 1$, $(20000 Q_0)^2 \leq x/(2\delta_0)$ and
--   $2Q_0 \leq (2\sqrt{x/(2\delta_0)})^{0.6}$,
--   \[ \int_{\mathfrak{M}_{\delta_0,Q_0}(x)} \Bigl|\sum_n a_n e(\alpha n)\Bigr|^2 d\alpha
--    \leq \frac{\log(2Q_0) + 2}{\log(2\sqrt{x/(2\delta_0)}) + c_E} \sum_n |a_n|^2 . \]
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/LargeSieveProof.lean:418 cor_12_2_5

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
open MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Helfgott

theorem cor_12_2_5_book_v2 {x δ₀ : ℝ} {Q₀ : ℕ} {a : ℕ → ℂ}
    (hprime : ∀ n, a n ≠ 0 → n.Prime ∧ √x < n) (hsummable : Summable fun n => ‖a n‖)
    (hQ₀ : 100000 ≤ Q₀) (hδ₀ : 1 ≤ δ₀)
    (hx : (20000 * (Q₀ : ℝ)) ^ 2 ≤ x / (2 * δ₀))
    (hρ : 2 * (Q₀ : ℝ) ≤ (2 * √(x / (2 * δ₀))) ^ (0.6 : ℝ)) :
    (∫ α in majorArcs δ₀ Q₀ x,
      ‖expSum (fun n => ((a n) : ℂ)) α‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      (Real.log (2 * (Q₀ : ℝ)) + 2) / (Real.log (2 * √(x / (2 * δ₀))) + cE) *
        (∑' n, ‖a n‖ ^ 2) := by sorry

end Helfgott
