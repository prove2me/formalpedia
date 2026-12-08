-- Prove2me | Theorems.hex_39.hex_61.Thm_Noba2018_Periodic_inverseMomentTransferFromMass
-- name    : Noba2018.Periodic.inverseMomentTransferFromMass
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:03:58.934478+00:00
-- url     : https://prove2.me/theorems/3961d52e-6863-5d1e-9b7c-553517a7567f
-- title:
--   inverse Moment Transfer From Mass
-- statement:
--   inverse Moment Transfer From Mass for the source periodic dividend profile or its scale function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic
import Theorems.hex_d5.hex_82.Thm_Noba2018_Periodic_compactInverseMoment

open MeasureTheory Set Filter Noba2018.Periodic
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Equal Stieltjes masses at all positive parameters transfer the exact
integrable inverse moment from one finite measure to the other. -/

theorem Noba2018.Periodic.inverseMomentTransferFromMass (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hI : IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) ν)
    (hM : ∀ s > 0, (∫ t in Ioi (0 : ℝ), (s+t)⁻¹ ∂μ) = ∫ t in Ioi (0 : ℝ), (s+t)⁻¹ ∂ν) :
    IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) μ ∧
      (∫ t in Ioi (0 : ℝ), t⁻¹ ∂μ) = ∫ t in Ioi (0 : ℝ), t⁻¹ ∂ν := by sorry
