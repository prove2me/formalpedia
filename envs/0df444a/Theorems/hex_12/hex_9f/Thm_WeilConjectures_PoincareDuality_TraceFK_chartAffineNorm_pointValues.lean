-- Prove2me | Theorems.hex_12.hex_9f.Thm_WeilConjectures_PoincareDuality_TraceFK_chartAffineNorm_pointValues
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartAffineNorm_pointValues
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:00:21.066417+00:00
-- url     : https://prove2.me/theorems/129fbbdb-bb62-56f7-a141-947447814554
-- title:
--   The norm at a point is the weighted product over the fibre
-- statement:
--   For a geometric point $s$ of $Y$ with values in an algebraically closed field, `fibreWeight f s t` is the length of the local ring of the fibre at the point $t$ above $s$. For $f$ finite flat between affine schemes and $x\in\Gamma(X)$, the value of the norm of $x$ at $s$ is $\prod_t x(t)^{\text{fibreWeight}(t)}$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_39.hex_63.Def_WeilConjectures_Etale_FinitePushforwardStalkHeavy1
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Mathlib
import Definitions.hex_6b.hex_ef.Def_WeilConjectures_Etale_TraceFlatFibreRank
import Definitions.hex_22.hex_f2.Def_WeilConjectures_Etale_TraceFlatNormalization
import Definitions.hex_1f.hex_dc.Def_WeilConjectures_PoincareDuality_TraceFKChartNormAffine
import Definitions.hex_cf.hex_29.Def_WeilConjectures_PoincareDuality_TraceFKChartNormPointEval

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.chartAffineNorm_pointValues {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsAffine X] [IsAffine Y] [IsLocallyNoetherian Y] [IsFinite f] [Flat f]
    {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y) (x : Γ(X, ⊤)) :
    let : Finite (FibPt f s) := fibPt_finite
    let : Fintype (FibPt f s) := Fintype.ofFinite _
    chartPointRingEval s (chartAffineNorm f x) =
      ∏ t : FibPt f s, chartPointRingEval t.val x ^ fibreWeight f s t := by sorry
