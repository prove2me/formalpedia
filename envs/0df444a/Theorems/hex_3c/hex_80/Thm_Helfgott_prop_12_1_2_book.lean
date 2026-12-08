-- Prove2me | Theorems.hex_3c.hex_80.Thm_Helfgott_prop_12_1_2_book
-- name    : Helfgott.prop_12_1_2_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-07T15:01:23.384716+00:00
-- url     : https://prove2.me/theorems/3c8097a2-61d2-524a-b6f9-46c6b3145e11
-- title:
--   Major-arc l2 mass bound, large sieve (book)
-- statement:
--   Proposition 12.1.2 of Helfgott (book normalisation): the $\ell^2$ bound over the major arcs for a
--   sequence supported on primes larger than $\sqrt{x}$. Let $a : \mathbb{N} \to \mathbb{C}$ vanish off
--   primes $> \sqrt{x}$ and be $\ell^1$, let $\delta_0 \geq 1$, $Q_0 \geq 1$ with $\delta_0 Q_0^2 \leq x/2$,
--   and suppose $C$ dominates the quotient of the weights $G_q$ at radius $2Q_0/(sq)$ versus
--   $2\sqrt{x/(2\delta_0)}/(sq)$ uniformly over all even $q \leq 2Q_0$ and $1 \leq s \leq 2Q_0/q$. Then
--   \[ \int_{\mathfrak{M}_{\delta_0,Q_0}(x)} \Bigl|\sum_n a_n e(\alpha n)\Bigr|^2 d\alpha \leq C \sum_n |a_n|^2, \]
--   the integral being taken over the major arcs with respect to Haar measure on $\mathbb{R}/\mathbb{Z}$.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/LargeSieveProof.lean:305 prop_12_1_2

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
open MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Helfgott

theorem prop_12_1_2_book {x δ₀ C : ℝ} {Q₀ : ℕ} {a : ℕ → ℂ}
    (hprime : ∀ n, a n ≠ 0 → n.Prime ∧ √x < n) (hsummable : Summable fun n => ‖a n‖)
    (hδ₀ : 1 ≤ δ₀) (hQ₀ : 1 ≤ (Q₀ : ℝ)) (hx : δ₀ * (Q₀ : ℝ) ^ 2 ≤ x / 2)
    (hC : ∀ q : ℕ, 1 ≤ q → Even q → (q : ℝ) ≤ 2 * (Q₀ : ℝ) → ∀ s : ℝ, 1 ≤ s → s ≤ 2 * (Q₀ : ℝ) / q →
      Gq q (2 * (Q₀ : ℝ) / (s * q)) ≤ C * Gq q (2 * √(x / (2 * δ₀)) / (s * q))) :
    (∫ α in majorArcs δ₀ Q₀ x, ‖expSum (fun n => ((a n) : ℂ)) α‖ ^ 2 ∂AddCircle.haarAddCircle)
      ≤ C * ∑' n, ‖a n‖ ^ 2 := by sorry

end Helfgott
