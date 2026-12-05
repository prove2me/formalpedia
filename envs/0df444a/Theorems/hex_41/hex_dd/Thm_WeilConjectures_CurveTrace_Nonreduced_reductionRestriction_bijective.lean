-- Prove2me | Theorems.hex_41.hex_dd.Thm_WeilConjectures_CurveTrace_Nonreduced_reductionRestriction_bijective
-- name    : WeilConjectures.CurveTrace.Nonreduced.reductionRestriction_bijective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:48.630032+00:00
-- url     : https://prove2.me/theorems/41dddcc1-730f-5d6c-b18a-acadd591c482
-- title:
--   Restriction to the reduction is bijective on $H^2_c(X,\mu_n)$
-- statement:
--   Let $k$ be algebraically closed, $j:X\to P$ an open immersion, $p:P\to\operatorname{Spec}k$ and $n\ge1$ invertible. The restriction $H^2(P,j_!\mu_n)\to H^2(P_{\mathrm{red}},j'_!\mu_n)$ to the reduced model (`reductionRestriction j n`) is bijective.
--   For an open immersion $j:X\to P$, `compactH j r` is the functor $F\mapsto H^r(P,j_!F)$; `HcTwo j n` is $H^2(P,j_!\mu_n)$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 59.45.2 (tag 04DZ), p. 65; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3, p. 306. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2b.hex_74.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveReduction

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.reductionRestriction_bijective
    {k : Type} [hk : Field k] [hAlg : IsAlgClosed k] {X P : Scheme.{0}}
    (j : X ⟶ P) [hOpen : IsOpenImmersion j] (p : P ⟶ Spec (.of k))
    (n : ℕ) [hnz : NeZero n] (hn : (n : k) ≠ 0) :
    Function.Bijective (reductionRestriction j n) := by sorry
