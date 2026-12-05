-- Prove2me | Theorems.hex_2c.hex_12.Thm_WeilConjectures_Etale_exists_locallyProjective_model_of_finite
-- name    : WeilConjectures.Etale.exists_locallyProjective_model_of_finite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:33:16.468133+00:00
-- url     : https://prove2.me/theorems/2c127f7f-84b0-5277-85ee-6382fe44ff7d
-- title:
--   A quasi-finite separated morphism into a locally projective one has a locally projective model
-- statement:
--   Let $K$ be a field, $P$ locally of finite type over $K$, $h:X\to P$ quasi-finite, separated, of finite type and quasi-compact with $X$ reduced, and $p:P\to T$ proper and locally projective over $K$. Then $hp$ has a model $c$ with $c.p$ locally projective over $K$ (through a finite model of $h$, finite morphisms being projective).
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.45.16 (tag 0B3I, a finite morphism is projective), p. 108; Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.42.6 (tag 01W5), p. 95. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4b.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKQfTrace

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK

theorem WeilConjectures.Etale.exists_locallyProjective_model_of_finite (K : Type) [Field K] {X P T : Scheme.{0}}
    (s : P ⟶ Spec (.of K)) [LocallyOfFiniteType s] (h : X ⟶ P) [LocallyQuasiFinite h]
    [LocallyOfFiniteType h] [IsSeparated h] [QuasiCompact h] [IsReduced X]
    (p : P ⟶ T) [IsProper p] (hp : LocallyProjective K p) :
    ∃ c : Model (h ≫ p), LocallyProjective K c.p := by sorry
