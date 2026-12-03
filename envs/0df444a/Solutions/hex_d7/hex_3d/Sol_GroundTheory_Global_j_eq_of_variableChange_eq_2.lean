-- Prove2me | solution 2 for GroundTheory.Global.j_eq_of_variableChange_eq
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:09:32.588163+00:00
-- url     : https://prove2.me/submissions/08aef8af-a8e9-4d9b-9290-25282f81b7d9

import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange

universe u
variable {F : Type u} [Field F]
open WeierstrassCurve

theorem solution {W W' : WeierstrassCurve F} [W.IsElliptic] [W'.IsElliptic]
    (C : VariableChange F) (h : C • W = W') : W'.j = W.j := by
  subst W'
  exact WeierstrassCurve.variableChange_j W C

