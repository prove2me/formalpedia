-- Prove2me | Theorems.hex_13.hex_d3.Thm_WeilConjectures_CurveTrace_Nonreduced_relativeDimension_one_of_flat_quasiFinite_affineLine
-- name    : WeilConjectures.CurveTrace.Nonreduced.relativeDimension_one_of_flat_quasiFinite_affineLine
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:38:55.08792+00:00
-- url     : https://prove2.me/theorems/13d3148a-1a64-5974-91ee-4d09aa93bb68
-- title:
--   A flat quasi-finite scheme over the affine line has relative dimension one
-- statement:
--   Let $k$ be an infinite field, $u:X\to\mathbb A^1_k$ flat, quasi-finite and of finite presentation, and $g:\mathbb A^1_k\to\operatorname{Spec}k$ locally of finite type. Then $g\circ u$ has relative dimension $1$ (`HasRelativeDimension 1`).
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.21.10 (tag 02NH), p. 38, Lemma 29.26.9 (tag 03HV) and Lemma 29.26.10 (tag 01UA), p. 47; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.2, p. 305. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f3.hex_9b.Def_AlgebraicGeometry_Scheme_Hom_EventualRelativeDimension

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry

theorem WeilConjectures.CurveTrace.Nonreduced.relativeDimension_one_of_flat_quasiFinite_affineLine {k : Type} [Field k] [Infinite k]
    {X : Scheme.{0}} (u : X ⟶ Spec (.of (Polynomial k))) [Flat u] [LocallyOfFinitePresentation u]
    [LocallyQuasiFinite u] (g : Spec (.of (Polynomial k)) ⟶ Spec (.of k)) [LocallyOfFiniteType g] :
    (u ≫ g).HasRelativeDimension 1 := by sorry
