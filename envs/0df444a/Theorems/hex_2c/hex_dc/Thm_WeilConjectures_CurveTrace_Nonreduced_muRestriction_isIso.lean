-- Prove2me | Theorems.hex_2c.hex_dc.Thm_WeilConjectures_CurveTrace_Nonreduced_muRestriction_isIso
-- name    : WeilConjectures.CurveTrace.Nonreduced.muRestriction_isIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:37:35.684885+00:00
-- url     : https://prove2.me/theorems/2cdc4dd6-719b-5378-9d2a-3a08f9724bd9
-- title:
--   Restriction of $\mu_n$ along any morphism of schemes over an algebraically closed field is an isomorphism
-- statement:
--   Let $k$ be algebraically closed, $c:Y\to\operatorname{Spec}k$, $f:T\to Y$ and $n\ge1$ invertible in $k$. The restriction map $f^*\mu_{Y,n}\to\mu_{T,n}$ (`muRestriction f n`) is an isomorphism (both sheaves are constant, $\mu_n(k)\cong\mathbb Z/n$).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3, p. 306. $\mu_n$ is the constant sheaf $\mu_n(k)$ over $k$. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2b.hex_74.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveReduction

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.muRestriction_isIso
    {k : Type} [hk : Field k] [hAlg : IsAlgClosed k] {Y T : Scheme.{0}}
    (f : T ⟶ Y) (c : Y ⟶ Spec (.of k))
    (n : ℕ) [hnz : NeZero n] (hn : (n : k) ≠ 0) :
    IsIso (muRestriction f n) := by sorry
