-- Prove2me | Theorems.hex_27.hex_7e.Thm_WeilConjectures_CurveTrace_Trace_IteratedBaseChange_smallEtalePushforwardComp_assoc
-- name    : WeilConjectures.CurveTrace.Trace.IteratedBaseChange.smallEtalePushforwardComp_assoc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:10.460546+00:00
-- url     : https://prove2.me/theorems/277e0f38-a795-57b4-a882-b4fdfd77c360
-- title:
--   Associativity of the composition isomorphisms of pushforwards
-- statement:
--   For $W\xrightarrow fX\xrightarrow gY\xrightarrow lZ$ (universe $0$), the two isomorphisms $(l\circ g\circ f)_*\cong l_*g_*f_*$ built from the composition isomorphisms of étale pushforwards agree.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

theorem WeilConjectures.CurveTrace.Trace.IteratedBaseChange.smallEtalePushforwardComp_assoc {W X Y Z : Scheme.{0}}
    (f : W ⟶ X) (g : X ⟶ Y) (l : Y ⟶ Z) :
    Functor.isoWhiskerRight (smallEtalePushforwardComp f g) (smallEtalePushforward l) ≪≫
      smallEtalePushforwardComp (f ≫ g) l ≪≫
      eqToIso (congrArg smallEtalePushforward (Category.assoc f g l)) =
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (smallEtalePushforward f) (smallEtalePushforwardComp g l) ≪≫
      smallEtalePushforwardComp f (g ≫ l) := by sorry
