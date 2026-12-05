-- Prove2me | Theorems.hex_22.hex_6d.Thm_Kyprianou_Ch08_StageB_normalisedTiltedScalePrimitiveLaplaceV1
-- name    : Kyprianou.Ch08.StageB.normalisedTiltedScalePrimitiveLaplaceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:13:19.203188+00:00
-- url     : https://prove2.me/theorems/226dd814-1aba-590d-9348-ffaf199b8ccd
-- title:
--   Laplace transform of the normalised tilted scale primitive
-- statement:
--   Damp a scale function by an exponent above the right root. At each positive transform parameter, the Laplace transform of the damped scale plus the damping coefficient times its primitive, scaled by the physical drift, matches the cumulative transform of the damped renewal series.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_9f.hex_40.Thm_AvramDividend_Classical_positive_laplace_interval_primitive_real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.normalisedTiltedScalePrimitiveLaplaceV1 (ψ W : ℝ → ℝ) (q θ d : ℝ) (hθ : 0 < θ)
    (hΦ : Phi ψ q < θ) (hQ : IsQScale ψ q W)
    (hDom : IsScaleTransformDomainBridge ψ q) :
    let F := fun x : ℝ => Real.exp (-θ*x) * W x
    let U := fun x : ℝ => d * (F x + θ * ∫ s in (0 : ℝ)..x, F s)
    ∀ b : ℝ, 0 < b →
      IntegrableOn (fun x => Real.exp (-b*x) * U x) (Ioi 0) volume ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-b*x) * U x) =
        d * (θ+b) / (b * (ψ (θ+b) - q)) := by sorry
