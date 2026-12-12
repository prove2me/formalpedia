-- Prove2me | Theorems.hex_0b.hex_cc.Thm_HalleyGeometry_card_poles_odd_prime
-- name    : HalleyGeometry.card_poles_odd_prime
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T13:14:18.664208+00:00
-- url     : https://prove2.me/theorems/0bcc6b96-5f11-5a79-8899-0424fe0be870
-- title:
--   The exact number of iterated Halley poles over an odd prime field
-- statement:
--   Let $p$ be an odd prime and consider the Halley map
--   $$H([u:v])=[u(u^2-3v^2):v(3u^2-v^2)]$$
--   on the projective line over $\mathbb F_p$. For any integer $k\geq0$, the number of points that map to infinity under $H^k$ is
--   $$
--   \#\{x\in\mathbb P^1(\mathbb F_p):H^k(x)=\infty\}
--   =\gcd\bigl(3^k,p-\chi_p(-1)\bigr),
--   $$
--   where $\chi_p$ is the quadratic character. The second argument of the greatest common divisor is $p-1$ when $p\equiv1\pmod4$ and $p+1$ when $p\equiv3\pmod4$.
--
--   The projective points are represented in Lean by $(a,1)$ and $(1,0)$, and the pole condition is vanishing of the second coordinate of the iterated homogeneous map. The classical Cayley conjugacy appears in [Amat, Busquier and Plaza, Theorem 4.5](https://doi.org/10.1017/S1446181100003539).
-- source:
--   Lean handoff D9, Halley poles on a Gaussian cubic torus, equation (3) (prime-field count). For the classical Cayley conjugacy, see Amat, Busquier and Plaza, On the Dynamics of a Family of Third-Order Iterative Functions, Theorem 4.5, p. 349. https://doi.org/10.1017/S1446181100003539

import Mathlib

theorem HalleyGeometry.card_poles_odd_prime (p : ℕ) [Fact p.Prime] (hp₂ : p ≠ 2) (k : ℕ) :
    let halley : ZMod p × ZMod p → ZMod p × ZMod p := fun x =>
      (x.1 * (x.1 ^ 2 - 3 * x.2 ^ 2), x.2 * (3 * x.1 ^ 2 - x.2 ^ 2))
    let representative : Option (ZMod p) → ZMod p × ZMod p := fun x =>
      match x with | none => (1, 0) | some a => (a, 1)
    Nat.card {x : Option (ZMod p) // (halley^[k] (representative x)).2 = 0} =
      Nat.gcd (3 ^ k) (if p % 4 = 3 then p + 1 else p - 1) := by sorry
