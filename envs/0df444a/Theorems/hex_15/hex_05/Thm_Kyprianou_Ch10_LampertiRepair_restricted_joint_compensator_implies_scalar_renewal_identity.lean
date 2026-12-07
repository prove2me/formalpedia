-- Prove2me | Theorems.hex_15.hex_05.Thm_Kyprianou_Ch10_LampertiRepair_restricted_joint_compensator_implies_scalar_renewal_identity
-- name    : Kyprianou.Ch10.LampertiRepair.restricted_joint_compensator_implies_scalar_renewal_identity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:48:38.357339+00:00
-- url     : https://prove2.me/theorems/1505c3ad-6130-5024-9004-7cc356b0b576
-- title:
--   Fubini turns a restricted compensated martingale test into a scalar renewal identity
-- statement:
--   Joint integrability on the finite interval allows the time and tested history integrals to be swapped.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.restricted_joint_compensator_implies_scalar_renewal_identity {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (H : ℝ × Ω → ℝ) (hH : Measurable H)
    (A : Set Ω) (a b ψ : ℝ) (hab : a ≤ b)
    (hJ : Integrable H ((volume.restrict (Ioc a b)).prod (P.restrict A)))
    (ha : Integrable (fun w => H (a,w)) (P.restrict A))
    (hb : Integrable (fun w => H (b,w)) (P.restrict A))
    (hm : (∫ w in A, H (b,w) - ψ * (∫ s in a..b, H (s,w)) ∂P) =
      ∫ w in A, H (a,w) ∂P) :
    (∫ w in A, H (b,w) ∂P) - (∫ w in A, H (a,w) ∂P) =
      ψ * ∫ s in a..b, (∫ w in A, H (s,w) ∂P) := by sorry
