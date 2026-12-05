-- Prove2me | Theorems.hex_33.hex_e6.Thm_WeilConjectures_CurveTrace_Nonreduced_normalizedComponent_models_iso_over
-- name    : WeilConjectures.CurveTrace.Nonreduced.normalizedComponent_models_iso_over
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:37.121345+00:00
-- url     : https://prove2.me/theorems/33e6f2dd-0375-5690-9ca4-b1834a28cd53
-- title:
--   Two normalizations of a component are isomorphic over the reduction
-- statement:
--   In the setting of `normalizedComponent_common_image`, there is an isomorphism $e:D_i\cong E_i$ with $E.\mathrm{map}_i\circ e=D.\mathrm{map}_i$.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.55.5 (tag 035Q), p. 143. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_f8.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTrace

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.normalizedComponent_models_iso_over
    {k : Type} [Field k] [IsAlgClosed k] {X P : Scheme.{0}} {j : X ⟶ P}
    {p : P ⟶ Spec (.of k)} (D E : NormalizedComponents j p)
    (i : irreducibleComponents X) :
    ∃ e : D.curve i ≅ E.curve i, e.hom ≫ E.map i = D.map i := by sorry
