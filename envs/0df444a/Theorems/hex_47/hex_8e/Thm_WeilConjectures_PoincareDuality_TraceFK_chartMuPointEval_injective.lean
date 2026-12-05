-- Prove2me | Theorems.hex_47.hex_8e.Thm_WeilConjectures_PoincareDuality_TraceFK_chartMuPointEval_injective
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartMuPointEval_injective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:12:07.013693+00:00
-- url     : https://prove2.me/theorems/478e6c1b-665d-5c34-b39d-6d899b51f1e7
-- title:
--   Evaluation of μ_n at a point is injective
-- statement:
--   If the base field contains a primitive $n$-th root of unity, the evaluation of the stalk of $\mu_n$ at $s$ is injective.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8f.hex_f3.Def_WeilConjectures_PoincareDuality_TraceFKChartNormMuPoint

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
variable {k K : Type} [Field k] [Field K] [IsSepClosed K] {Y : Scheme.{0}}
  (s : Spec (.of K) ⟶ Y)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.chartMuPointEval_injective {n : ℕ} [NeZero n] (c : Y ⟶ Spec (.of k))
    {ζ : k} (hζ : IsPrimitiveRoot ζ n) :
    Function.Injective (chartMuPointEval s n) := by sorry
