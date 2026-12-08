-- Prove2me | Theorems.hex_35.hex_63.Thm_Noba2018_Periodic_pickQuotientOriginLimit
-- name    : Noba2018.Periodic.pickQuotientOriginLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:42:38.764186+00:00
-- url     : https://prove2.me/theorems/3563edf2-ff47-5508-8107-cf96754ea79f
-- title:
--   Pick quotient origin limit
-- statement:
--   Recover the positive derivative at the exponent root from the quotient limit at zero.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- A finite strictly-positive Bernstein frequency measure contributes zero
at the origin from the right, no division by a possible atom at zero. -/

theorem Noba2018.Periodic.pickQuotientOriginLimit (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ t ∂μ, 0 < t)
    (d k : ℝ) (hd : 0 < d) :
    Tendsto (fun s : ℝ => (d+k*s+∫ t, s*(1+t)/(s+t) ∂μ)⁻¹)
      (𝓝[>] (0:ℝ)) (𝓝 d⁻¹) := by sorry
