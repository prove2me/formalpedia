-- Prove2me | Theorems.hex_12.hex_0f.Thm_WeilConjectures_Etale_L2ru1_restr_push_conj
-- name    : WeilConjectures.Etale.L2ru1.restr_push_conj
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:16.06881+00:00
-- url     : https://prove2.me/theorems/120f607a-9f7b-5a7b-ac19-bcc19038c6b8
-- title:
--   The restriction and pushforward composition isomorphisms are conjugate
-- statement:
--   For open immersions $v:X\to T$ and $t:T\to P$, the conjugate, for the adjunctions $(tv)^*\dashv(tv)_*$ and the composite of $t^*\dashv t_*$ and $v^*\dashv v_*$, of the inverse of the restriction composition isomorphism (`restrCompIso v t`) is the inverse of the pushforward composition isomorphism $(tv)_*\cong t_*v_*$ (`smallEtalePushforwardComp v t`).
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5), p. 90 (conjugate transformations of adjoint functors); Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Lemma 4.24.8 (tag 0B65) and Lemma 4.24.9 (tag 0DV0), p. 38. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange

open WeilConjectures WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale
open private FiniteFields.Etale.smallEtaleBaseChangeCompIso from Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality

theorem WeilConjectures.Etale.L2ru1.restr_push_conj {X T P : Scheme.{0}} (v : X ⟶ T) [IsOpenImmersion v] (t : T ⟶ P) [IsOpenImmersion t] :
    conjugateEquiv (restrAdj (v ≫ t)) ((restrAdj t).comp (restrAdj v)) (restrCompIso v t).inv =
      (smallEtalePushforwardComp v t).inv := by sorry
