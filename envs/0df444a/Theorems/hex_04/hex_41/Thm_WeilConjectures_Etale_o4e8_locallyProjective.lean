-- Prove2me | Theorems.hex_04.hex_41.Thm_WeilConjectures_Etale_o4e8_locallyProjective
-- name    : WeilConjectures.Etale.o4e8_locallyProjective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:08.071326+00:00
-- url     : https://prove2.me/theorems/0441816d-2584-51a5-b7a0-a2bf96b3a8d9
-- title:
--   Finite morphisms are locally projective
-- statement:
--   For $W$ locally of finite type over a field $K$ and a finite $p:M\to W$, $p$ is locally projective.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.45.16 (tag 0B3I), p. 108. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TorsionColim
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
set_option Elab.async false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.o4e8_locallyProjective (K : Type) [Field K] {M W : Scheme.{0}}
    (s : W ⟶ Spec (.of K)) [LocallyOfFiniteType s] (p : M ⟶ W) [IsFinite p] :
    LocallyProjective K p := by sorry
