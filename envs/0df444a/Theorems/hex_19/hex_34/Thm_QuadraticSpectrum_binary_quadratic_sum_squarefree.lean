-- Prove2me | Theorems.hex_19.hex_34.Thm_QuadraticSpectrum_binary_quadratic_sum_squarefree
-- name    : QuadraticSpectrum.binary_quadratic_sum_squarefree
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T10:57:03.099058+00:00
-- url     : https://prove2.me/theorems/193426a0-fa86-5db3-97f3-e9bc44ecb3a7
-- title:
--   The binary Eisenstein norm spectrum at odd squarefree moduli
-- statement:
--   Let $n$ be positive, odd, squarefree, and coprime to $3$. Let $t$ be a unit modulo $n$. With the standard additive character $e_n$ and Jacobi symbol $(\cdot/n)$,
--   $$
--   \sum_{x,y\bmod n}e_n\bigl(t(x^2-xy+y^2)\bigr)=n\left(\frac{-3}{n}\right).
--   $$
--   The sum is independent of the unit frequency $t$. [Cai, Chen, Lipton and Lu, equations (1)–(2) and Lemma 2.1](https://arxiv.org/pdf/1005.2632#page=4)
-- source:
--   A quadratic lift has a public unit-frequency spectrum, equation (2) in the odd squarefree case (Lean handoff C5). General quadratic-sum background: Cai, Chen, Lipton and Lu, equations (1)–(2) and Lemma 2.1, https://arxiv.org/pdf/1005.2632#page=4

import Mathlib
open scoped BigOperators

theorem QuadraticSpectrum.binary_quadratic_sum_squarefree (n : ℕ) [NeZero n] (hn : Squarefree n) (hodd : Odd n)
    (h3 : ¬ 3 ∣ n) (t : ZMod n) (ht : IsUnit t) :
    (∑ z : ZMod n × ZMod n, ZMod.stdAddChar (t * (z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2))) =
      (n : ℂ) * (jacobiSym (-3) n : ℂ) := by sorry
