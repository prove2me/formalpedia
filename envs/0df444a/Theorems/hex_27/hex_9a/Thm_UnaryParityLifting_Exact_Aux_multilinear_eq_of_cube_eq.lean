-- Prove2me | Theorems.hex_27.hex_9a.Thm_UnaryParityLifting_Exact_Aux_multilinear_eq_of_cube_eq
-- name    : UnaryParityLifting.Exact.Aux.multilinear_eq_of_cube_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:11:19.847589+00:00
-- url     : https://prove2.me/theorems/279a1cc9-4f20-567a-b7da-13aab0e58afe
-- title:
--   Multilinear polynomials agreeing on the Boolean cube are equal
-- statement:
--   Let $V$ be a set of variables and let $p,q\in\mathbb R[x_v : v\in V]$ be **multilinear** polynomials, i.e. every monomial occurring in $p$ or $q$ has every exponent at most $1$. If
--   $$p(x)=q(x)\qquad\text{for every }x\in\{0,1\}^V,$$
--   then $p=q$ as formal polynomials.
--
--   This is the uniqueness of the multilinear representative of a function on the Boolean cube. It is the step used at the end of the proof of Theorem 4.3 (p.15): "Both sides of (4.6) are multilinear polynomials. Their equality on the Boolean cube therefore gives a formal polynomial identity, with no Boolean-axiom multipliers required."
--
--   **Formalization Note** A point of the cube is $x : V \to \mathrm{Bool}$, evaluated through `realBit`.
-- source:
--   Alekseev, Lifting to Unary Sherali–Adams over Parities, STOC 2027 submission #567 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/567.pdf, p.15, proof of Theorem 4.3 (last paragraph)

import Mathlib
import Definitions.hex_83.hex_2e.Def_UnaryParityLifting_Exact_conicalRepresentations

namespace UnaryParityLifting.Exact.Aux

theorem multilinear_eq_of_cube_eq {V : Type*} (p q : MvPolynomial V ℝ)
    (hp : Multilinear p) (hq : Multilinear q)
    (h : ∀ x : V → Bool, MvPolynomial.eval (fun v => realBit (x v)) p =
      MvPolynomial.eval (fun v => realBit (x v)) q) : p = q := by sorry

end UnaryParityLifting.Exact.Aux
