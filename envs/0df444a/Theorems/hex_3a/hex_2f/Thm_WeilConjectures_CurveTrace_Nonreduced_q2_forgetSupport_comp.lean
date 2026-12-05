-- Prove2me | Theorems.hex_3a.hex_2f.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_forgetSupport_comp
-- name    : WeilConjectures.CurveTrace.Nonreduced.q2_forgetSupport_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:30:14.737823+00:00
-- url     : https://prove2.me/theorems/3a2f9f39-8327-54d4-8fa9-d2516963594f
-- title:
--   Forgetting supports along a composite of open immersions
-- statement:
--   Let $k$ be algebraically closed, $u:W\to U$, $j:U\to P$ open immersions, $p:P\to\operatorname{Spec}k$, $n\ge1$ invertible (with the restrictions of $\mu_n$ isomorphisms). For $z\in H^2(P,(ju)_!\mu_n)$, forgetting supports along $j$ of the image of $z$ under $(ju)_!\mu_n\to j_!\mu_n$ equals forgetting supports along $ju$ of $z$.
--   `q2OpenSheafMap u j n` is the inclusion $(ju)_!\mu_n\to j_!\mu_n$ of compactly supported Kummer coefficients along an open immersion $u$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Lemma 1.1.4, p. 307. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e2.hex_6c.Def_WeilConjectures_CurveTrace_Nonreduced_Q2OpenSheafMap

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.CurveTrace.Nonreduced.q2_forgetSupport_comp {k : Type} [Field k] [IsAlgClosed k]
    {W U P : Scheme.{0}} (u : W ⟶ U) [IsOpenImmersion u]
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of k))
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    [IsIso (muRestriction j n)] [IsIso (muRestriction u n)] [IsIso (muRestriction (u ≫ j) n)]
    (z : HcTwo (u ≫ j) n) :
    forgetSupport j n (Sheaf.H.map (q2OpenSheafMap u j n) 2 z) =
      forgetSupport (u ≫ j) n z := by sorry
