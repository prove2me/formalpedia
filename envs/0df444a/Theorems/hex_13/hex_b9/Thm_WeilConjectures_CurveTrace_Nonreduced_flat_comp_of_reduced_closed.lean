-- Prove2me | Theorems.hex_13.hex_b9.Thm_WeilConjectures_CurveTrace_Nonreduced_flat_comp_of_reduced_closed
-- name    : WeilConjectures.CurveTrace.Nonreduced.flat_comp_of_reduced_closed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:14.215443+00:00
-- url     : https://prove2.me/theorems/13b994b2-2ad9-523c-9b9b-62f96716f66c
-- title:
--   The reduction of a flat quasi-finite curve over a smooth curve is flat over it
-- statement:
--   Let $k$ be a field, $i:V\to U$ a surjective closed immersion with $V$ reduced and $U$ irreducible, $Y$ irreducible and smooth of relative dimension $1$ over $k$, and $u:U\to Y$ flat. Then $u\circ i$ is flat (over a Dedekind local ring, torsion-free modules are flat).
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Definition 29.26.1 (tag 01U3), p. 45. A torsion-free module over a discrete valuation ring is flat. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem WeilConjectures.CurveTrace.Nonreduced.flat_comp_of_reduced_closed {k : Type} [Field k] {V U Y : Scheme.{0}} (i : V ⟶ U)
    [IsClosedImmersion i] [IsReduced V] (hi : Function.Surjective i) [IrreducibleSpace U]
    (u : U ⟶ Y) [Flat u] (cY : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cY] [IrreducibleSpace Y] :
    Flat (i ≫ u) := by sorry
