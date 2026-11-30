-- Prove2me | Theorems.hex_2e.hex_29.Thm_MarkovScattering_shuffleWeight_eq_prefixProducts
-- name    : MarkovScattering.shuffleWeight_eq_prefixProducts
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:15:03.179455+00:00
-- url     : https://prove2.me/theorems/2e29f63a-ae3a-4ec4-9d72-3030462ef867
-- title:
--   The two-sequence shuffle recurrence factors into reciprocal products
-- statement:
--   Let $x,y$ be sequences in a field with $x_0=y_0=0$, and let $p,q$ be nonnegative integers. Assume $x_a+y_b\ne0$ for $0\le a\le p$, $0\le b\le q$ and $(a,b)\ne(0,0)$. The shuffle recurrence at $(p,q)$, with boundary start $1$ and step denominator $x_a+y_b$, equals $\prod_{a=1}^p x_a^{-1}\prod_{b=1}^q y_b^{-1}$.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/Shuffle.lean#L58-L84

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Field.Basic
import Definitions.hex_27.hex_e1.Def_MarkovScatteringPlanar_Shuffle

set_option autoImplicit false

open MarkovScattering
open MarkovScattering
variable {K : Type*} [Field K]

theorem MarkovScattering.shuffleWeight_eq_prefixProducts (x y : ℕ → K) (p q : ℕ)
    (hx : x 0 = 0) (hy : y 0 = 0)
    (h : ∀ a ≤ p, ∀ b ≤ q, (a, b) ≠ (0, 0) → x a + y b ≠ 0) :
    shuffleWeight x y p q = prefixProduct x p * prefixProduct y q := by sorry
