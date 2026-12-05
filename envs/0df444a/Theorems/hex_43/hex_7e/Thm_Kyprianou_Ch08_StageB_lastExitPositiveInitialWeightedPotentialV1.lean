-- Prove2me | Theorems.hex_43.hex_7e.Thm_Kyprianou_Ch08_StageB_lastExitPositiveInitialWeightedPotentialV1
-- name    : Kyprianou.Ch08.StageB.lastExitPositiveInitialWeightedPotentialV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:30:38.057588+00:00
-- url     : https://prove2.me/theorems/437ee983-76d7-58c5-b890-fea62745d544
-- title:
--   Evaluate the weighted unrestricted potential from a positive initial reserve
-- statement:
--   Evaluate the weighted unrestricted potential from a positive initial reserve.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_54.hex_d6.Thm_Kyprianou_Ch08_StageB_scaleResolventConvolutionIdentityV1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.lastExitPositiveInitialWeightedPotentialV1 (ψ U V : ℝ → ℝ) (d q y : ℝ)
    (hq : 0 < q) (hy : 0 < y) (hU : IsQScale ψ 0 U) (hV : IsQScale ψ q V)
    (hDom : ∀ p : ℝ, 0 ≤ p → IsScaleTransformDomainBridge ψ p) :
    q * (∫ x in Ici (0 : ℝ), unrestrictedPotentialDensity ψ q V (x-y) * (d * U x)) =
      d * deriv (Phi ψ) q * Real.exp (Phi ψ q*y) - d * V y + d * U y := by sorry
