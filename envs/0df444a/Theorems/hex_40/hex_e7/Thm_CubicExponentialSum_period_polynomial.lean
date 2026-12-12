-- Prove2me | Theorems.hex_40.hex_e7.Thm_CubicExponentialSum_period_polynomial
-- name    : CubicExponentialSum.period_polynomial
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T10:57:05.784079+00:00
-- url     : https://prove2.me/theorems/40e718ed-a775-5669-9c35-ebac7dd0b41c
-- title:
--   The cubic period polynomial and its Eisenstein parameters
-- statement:
--   Let $p\equiv1\pmod3$ be prime, $a\in\mathbb F_p^\times$, and let $g$ generate $\mathbb F_p^\times$. Write $W_p(b)=\sum_{x\in\mathbb F_p}\exp(2\pi i bx^3/p)$. There are integers $A,B$ with $A\equiv1\pmod3$ and $4p=A^2+27B^2$ such that
--   $$
--   (X-W_p(a))(X-W_p(ag))(X-W_p(ag^2))=X^3-3pX-pA.
--   $$
--   [Berndt and Evans, *Sums of Gauss, Jacobi, and Jacobsthal*, Theorems 3.4 and 3.6](https://mathweb.ucsd.edu/~revans/GaussJacobi1979.pdf#page=11)
-- source:
--   Berndt and Evans, Sums of Gauss, Jacobi, and Jacobsthal, J. Number Theory 11 (1979), Theorems 3.4 and 3.6, https://mathweb.ucsd.edu/~revans/GaussJacobi1979.pdf#page=11 (Lean handoff C2)

import Mathlib
open scoped BigOperators

theorem CubicExponentialSum.period_polynomial (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1)
    (a : ZMod p) (ha : a ≠ 0) (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Submonoid.powers g) :
    let w : ZMod p → ℂ := fun b => ∑ x : ZMod p, ZMod.stdAddChar (b * x ^ 3)
    ∃ A B : ℤ, A % 3 = 1 ∧ 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2 ∧
      ∀ X : ℂ, (X - w a) * (X - w (a * g)) * (X - w (a * (g : ZMod p) ^ 2)) =
        X ^ 3 - 3 * (p : ℂ) * X - (p : ℂ) * (A : ℂ) := by sorry
