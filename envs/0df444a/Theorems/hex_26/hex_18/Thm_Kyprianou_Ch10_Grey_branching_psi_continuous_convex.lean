-- Prove2me | Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
-- name    : Kyprianou.Ch10.Grey.branching_psi_continuous_convex
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:23:31.26559+00:00
-- url     : https://prove2.me/theorems/26188ec6-84b2-5424-92f9-dfb3d5c82905
-- title:
--   Continuity and convexity of the genuine branching mechanism
-- statement:
--   The second-order Lévy integrability condition gives a common envelope on bounded parameter sets. Dominated convergence yields continuity; convexity of the exponential jump kernel survives integration and addition of affine and Gaussian terms.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Mul

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.branching_psi_continuous_convex (T : Mechanism.Parameters) :
    (∀ θ : Time, Integrable (Mechanism.jumpIntegrand θ) T.jumps) ∧
    Continuous (Mechanism.psi T) ∧
    ConvexOn ℝ (Ici 0) (fun x : ℝ => Mechanism.psi T (Real.toNNReal x)) := by sorry
