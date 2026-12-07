-- Prove2me | Theorems.hex_12.hex_fd.Thm_Kyprianou_Ch10_Grey_conservative_of_finite_right_slope
-- name    : Kyprianou.Ch10.Grey.conservative_of_finite_right_slope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T09:10:03.144222+00:00
-- url     : https://prove2.me/theorems/12fd30d5-8dc6-51cb-9a81-e865e50d0335
-- title:
--   Finite right slope and zero killing imply conservativeness
-- statement:
--   A local linear bound on the cumulant flow prevents the solution starting at zero from becoming positive. At parameter zero, the Laplace transform gives the probability that the population is finite.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.EReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

/-- A nonnegative scalar flow with F(0)=0 and a local linear upper bound on
the derivative cannot leave zero. The argument only needs the bound on the
initial segment up to the first hit of a small level. -/

theorem Kyprianou.Ch10.Grey.conservative_of_finite_right_slope
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hT : HasIdentifiedMechanism Y T) (hkill : T.killing = 0)
    (r : ℝ) (hr : HasRightSlope (Mechanism.psi T) (r : EReal)) :
    ConservativePopulation Y := by sorry
