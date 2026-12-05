-- Prove2me | Theorems.hex_0c.hex_5e.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNormMu_app_affine_unit
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartNormMu_app_affine_unit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:07:21.24545+00:00
-- url     : https://prove2.me/theorems/0c5ef4a3-fac7-5ea9-bfaf-039bb397e96e
-- title:
--   The norm on μ_n over affine étale objects
-- statement:
--   Here $f:X\to Y$ is finite and flat over a locally noetherian $Y$, and the norm of $f$ sends functions on $f^{-1}(V)$ to functions on $V$. Over an affine étale $U$, the norm on $f_*\mu_n$ is the norm of functions.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6e.hex_b0.Def_WeilConjectures_PoincareDuality_TraceFKChartNormKummer

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FiniteFields.Etale Opposite
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.chartNormMu_app_affine_unit {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsFinite f] [Flat f] [IsLocallyNoetherian Y] (n : ℕ) (V : Y.AffineEtale) :
    let U := (Scheme.AffineEtale.Spec Y).obj V
    let U' := (smallEtaleBaseChange f).obj U
    let _ : IsAffine U.left := inferInstanceAs (IsAffine (Spec _))
    ∀ z : ToType ((mu X n).obj.obj (op U')),
      (Gm.unit Y ((kernel.ι (n • 𝟙 (Gm Y))).hom.app (op U)
        ((chartNormMu f n).hom.app (op U) z))).val =
        chartNormOver f U (Gm.unit X ((kernel.ι (n • 𝟙 (Gm X))).hom.app (op U') z)).val := by sorry
