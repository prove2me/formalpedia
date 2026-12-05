-- Prove2me | Theorems.hex_07.hex_c9.Thm_WeilConjectures_PoincareDuality_TraceFK_qfTraceConst_app
-- name    : WeilConjectures.PoincareDuality.TraceFK.qfTraceConst_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:10:36.29298+00:00
-- url     : https://prove2.me/theorems/07c98ff2-707e-5bba-a02e-d764630e447a
-- title:
--   The constant quasi-finite trace is the trace after the comparison of constant coefficients
-- statement:
--   Let $f:X\to Y$ be flat and locally of finite presentation, with a model $c$ whose map $c.p$ is finite. For an abelian group $A$, the constant trace of $c$ at $A$ equals the map induced by $f^*A_Y\cong A_X$ followed by the trace of $c$ at $A_Y$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The quasi-finite trace on constants commutes with base change”, which follows Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Lemma 1.1, p. 135 (PDF p. 151): the trace mapping f_*f^*F → F of a quasi-finite flat morphism, Σ n(β)·s_β on stalks. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1
import Mathlib

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.qfTraceConst_app {X Y : Scheme.{0}} {f : X ⟶ Y} [Flat f] [LocallyOfFinitePresentation f]
    (c : Model f) [IsFinite c.p] (A : Ab.{1}) :
    (qfTraceConst c).app A =
      (higher c 0).map (constIso f A).inv ≫ (qfTrace c).app (const Y A) := by sorry
