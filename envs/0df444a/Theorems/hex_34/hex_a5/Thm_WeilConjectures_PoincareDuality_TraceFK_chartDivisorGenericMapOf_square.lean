-- Prove2me | Theorems.hex_34.hex_a5.Thm_WeilConjectures_PoincareDuality_TraceFK_chartDivisorGenericMapOf_square
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartDivisorGenericMapOf_square
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:38:48.964162+00:00
-- url     : https://prove2.me/theorems/34a5fca9-2ea7-5d73-ae0f-2ad9d9d41b3d
-- title:
--   The generic fibre square commutes
-- statement:
--   The map of generic fibres commutes with the projections.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_37.hex_4f.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorGenericAbstract

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
variable {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {g : X' ⟶ Y'}
  {u : X' ⟶ X} {v : Y' ⟶ Y} (h : IsPullback u g f v)
  (V : Y.Etale) {D : X.Etale} (e : D ⟶ (smallEtaleBaseChange f).obj V)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.chartDivisorGenericMapOf_square :
    chartDivisorGenericMapOf h V e ≫ pullback.fst V.hom v =
      pullback.fst D.hom u ≫ e.left ≫ pullback.fst V.hom f := by sorry
