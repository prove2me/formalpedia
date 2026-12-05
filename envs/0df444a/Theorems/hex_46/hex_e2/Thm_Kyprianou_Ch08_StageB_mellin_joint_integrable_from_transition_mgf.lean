-- Prove2me | Theorems.hex_46.hex_e2.Thm_Kyprianou_Ch08_StageB_mellin_joint_integrable_from_transition_mgf
-- name    : Kyprianou.Ch08.StageB.mellin_joint_integrable_from_transition_mgf
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:57:17.445612+00:00
-- url     : https://prove2.me/theorems/46e265d9-3203-513d-87b4-bea1e2f7ad46
-- title:
--   Joint Mellin kernel integrability from the OU transition moment formula
-- statement:
--   For a deterministic initial state with finite H weight, the actual OU transition exponential moments imply that the joint time marginal and positive Mellin kernel are integrable. This is the product integrability required even after restricting to past events.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Function
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.mellin_joint_integrable_from_transition_mgf {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z) (A : ℝ → ℝ) (hA : Measurable A)
    (c y ν : ℝ) (hc : 0 < c)
    (hIy : IntegrableOn (fun u : ℝ => Real.exp (u*y-A u) * u^(ν-1)) (Ioi 0))
    (hMGF : ∀ v : ℝ, 0 < v →
      Integrable (fun w => Real.exp (v*Z w)) P ∧
      (∫ w, Real.exp (v*Z w) ∂P) = Real.exp ((c*v)*y + A v - A (c*v))) :
    Integrable (fun p : Ω × ℝ => Real.exp (p.2*Z p.1-A p.2)*p.2^(ν-1))
      (P.prod (volume.restrict (Ioi (0 : ℝ)))) := by sorry
