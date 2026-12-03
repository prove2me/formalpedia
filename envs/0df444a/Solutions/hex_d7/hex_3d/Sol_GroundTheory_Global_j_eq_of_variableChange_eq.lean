-- Prove2me | solution 1 for GroundTheory.Global.j_eq_of_variableChange_eq
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:09:08.14279+00:00
-- url     : https://prove2.me/submissions/38e596d5-2126-42e4-bdcc-b0254a625d8a

import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange


set_option autoImplicit false

theorem solution {F : Type _} [Field F] {W W' : WeierstrassCurve F} [W.IsElliptic] [W'.IsElliptic] (C : WeierstrassCurve.VariableChange F) (h : C • W = W') : W'.j = W.j := by
  subst W'
  exact WeierstrassCurve.variableChange_j W C
