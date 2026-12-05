-- Prove2me | Theorems.hex_41.hex_dd.Thm_WeilConjectures_PoincareDuality_TraceFK_chartMuPoint_component
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartMuPoint_component
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:12:06.92175+00:00
-- url     : https://prove2.me/theorems/41dde856-1920-527f-98a2-96e4ed949e0e
-- title:
--   Evaluation of μ_n at points of the fibre
-- statement:
--   The evaluation of $\mu_n$ at a geometric point is compatible with the component of the stalk of $f_*f^*\mu_n$ at a point $t$ of the fibre.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Definitions.hex_f2.hex_d6.Def_WeilConjectures_Etale_TraceFlatWeightedStalk
import Definitions.hex_8f.hex_f3.Def_WeilConjectures_PoincareDuality_TraceFKChartNormMuPoint

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.chartMuPoint_component {X Y : Scheme.{0}} (f : X ⟶ Y) {K : Type}
    [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y) (t : FibPt f s) (n : ℕ) :
    (componentIso f s (mu Y n) t).hom ≫ chartMuPointEval s n =
      (Scheme.pointSmallEtale t.val).sheafFiber.map (flat f (betaMu f n)) ≫
        chartMuPointEval t.val n := by sorry
