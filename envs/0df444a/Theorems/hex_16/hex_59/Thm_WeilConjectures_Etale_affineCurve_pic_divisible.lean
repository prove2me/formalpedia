-- Prove2me | Theorems.hex_16.hex_59.Thm_WeilConjectures_Etale_affineCurve_pic_divisible
-- name    : WeilConjectures.Etale.affineCurve_pic_divisible
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:44.791149+00:00
-- url     : https://prove2.me/theorems/16596917-31da-54d4-acea-a9baafe2d2a0
-- title:
--   The Picard group of an affine smooth curve is $n$-divisible
-- statement:
--   Let $k$ be an algebraically closed field and $X$ an integral affine scheme, smooth of relative dimension $1$ over $k$ (an affine smooth connected curve), and $n\ge 1$ with $n\neq 0$ in $k$. Then every class $x\in H^1(X_{\mathrm{et}},\mathbb G_m)=\operatorname{Pic}(X)$ is divisible by $n$: $x=n\,y$ for some $y$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, §5, the case of an affine smooth curve (Kummer sequence, finiteness of $H^q(X,\mu_n)$, vanishing for $q>1$), p. 56 (PDF p. 72). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.affineCurve_pic_divisible
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}} [IsIntegral X] [IsAffine X]
    (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]
    (n : ℕ) (hn0 : n ≠ 0) (hn : (n : k) ≠ 0) :
    ∀ x : (Gm X).H 1, ∃ y, n • y = x := by sorry
