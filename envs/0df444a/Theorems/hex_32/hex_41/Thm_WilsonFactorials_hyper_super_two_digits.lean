-- Prove2me | Theorems.hex_32.hex_41.Thm_WilsonFactorials_hyper_super_two_digits
-- name    : WilsonFactorials.hyper_super_two_digits
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T10:33:08.6697+00:00
-- url     : https://prove2.me/theorems/3241800a-1835-5afa-8779-56a9d623f79f
-- title:
--   Two base-$p$ digits of the Wilson quotient from the sum of hyperfactorial and superfactorial fourth powers
-- statement:
--   For a prime $p>3$, let $H=\prod_{k=1}^{p-1} k^k$, $S=\prod_{k=1}^{p-1} k!$ and $W_p=((p-1)!+1)/p$. Put
--   $$T=2+4p^2-8p^3-(H^4+S^4).$$
--   For every nonnegative integer $a$,
--   $$T\equiv p^2(4a+2pa^2)\pmod{p^4}\quad\Longleftrightarrow\quad W_p\equiv a\pmod{p^2}.$$
--   Thus $T$ modulo $p^4$ determines the first two base-$p$ digits of $W_p$. In particular, $p^3\mid T$ exactly when $p^2\mid (p-1)!+1$, and $p^4\mid T$ exactly when $p^3\mid (p-1)!+1$.
-- source:
--   Symmetric counterpart of the fourth-power difference calculation in https://prove2.me/theorems/87bb6845-1a3c-5ace-9986-2231f32922a7. The proof derives the sum and the two-digit criterion directly from factorial reflection.

import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Definitions.hex_fd.hex_26.Def_WilsonFactorials

theorem WilsonFactorials.hyper_super_two_digits (p : ℕ) (hp : p.Prime) (ho : 3 < p) :
    let H := WilsonFactorials.hyperFactorial (p - 1)
    let S := Nat.superFactorial (p - 1)
    let W := ((p - 1).factorial + 1) / p
    let T := 2+4*(p : ℤ)^2-8*(p : ℤ)^3-((H : ℤ)^4 + (S : ℤ)^4)
    (∀ a : ℕ, T ≡ (p : ℤ)^2*(4*(a : ℤ)+2*p*(a : ℤ)^2) [ZMOD (p : ℤ)^4] ↔
      W ≡ a [MOD p^2]) ∧
    (T ≡ 0 [ZMOD (p : ℤ)^3] ↔ p^2 ∣ (p-1).factorial + 1) ∧
    (T ≡ 0 [ZMOD (p : ℤ)^4] ↔ p^3 ∣ (p-1).factorial + 1) := by sorry
