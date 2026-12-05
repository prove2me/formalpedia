-- Prove2me | Theorems.hex_0d.hex_9f.Thm_WeilConjectures_Etale_exists_pullback_model
-- name    : WeilConjectures.Etale.exists_pullback_model
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:36.455852+00:00
-- url     : https://prove2.me/theorems/0d9f5236-3655-56a6-abfb-30110acc6871
-- title:
--   Models pull back along cartesian squares
-- statement:
--   Let $k$ be a field, $(v_X,u',u,v_Y)$ a cartesian square with $v_Y$ composed with $Y\to\operatorname{Spec}k$ locally of finite type, and $a$ a model of $u$ with $a.p$ locally projective over $k$. There are a model $a'$ of $u'$ and $v_P:a'.P\to a.P$ forming two cartesian squares with $a$, with $a'.p$ locally projective, and finite if $a.p$ is.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.44.9 (tag 02V6, base change of a locally projective morphism), p. 103; Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.44.7 (tag 01WE), p. 103. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4b.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKQfTrace

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK

theorem WeilConjectures.Etale.exists_pullback_model (k : Type) [Field k] {X Y X' Y' : Scheme.{0}} {u : X ⟶ Y} {u' : X' ⟶ Y'}
    {vX : X' ⟶ X} {vY : Y' ⟶ Y} (hX : IsPullback vX u' u vY) (a : Model u) (w : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType (vY ≫ w)] (ha : LocallyProjective k a.p) :
    ∃ (a' : Model u') (vPa : a'.P ⟶ a.P), IsPullback vX a'.j a.j vPa ∧ IsPullback vPa a'.p a.p vY ∧
      LocallyProjective k a'.p ∧ (IsFinite a.p → IsFinite a'.p) := by sorry
