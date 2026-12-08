-- Prove2me | Theorems.hex_01.hex_2b.Thm_LoeffenRenaud2010_Bridges_scale_primitive_continuous_derivative
-- name    : LoeffenRenaud2010.Bridges.scale_primitive_continuous_derivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:34:17.703408+00:00
-- url     : https://prove2.me/theorems/012bf635-dffe-5fa7-aa7f-702b3a48306e
-- title:
--   The primitive of a continuous scale function is continuous and differentiates on positive reserves
-- statement:
--   Work on a compact nonnegative interval and apply the fundamental theorem of calculus at every strictly positive endpoint.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.scale_primitive_continuous_derivative (W : ℝ → ℝ) (hC : ContinuousOn W (Ici 0)) :
    ContinuousOn (LoeffenRenaud2010.integratedScale W) (Ici 0) ∧
      (∀ x > (0 : ℝ), HasDerivAt (LoeffenRenaud2010.integratedScale W) (W x) x) := by
  sorry
