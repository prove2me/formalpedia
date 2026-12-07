-- Prove2me | Theorems.hex_45.hex_a7.Thm_Kyprianou_Ch10_Grey_conservative_no_killing
-- name    : Kyprianou.Ch10.Grey.conservative_no_killing
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T08:56:28.484127+00:00
-- url     : https://prove2.me/theorems/45a73078-56dc-5f09-8855-373b195351c6
-- title:
--   Conservativeness rules out intrinsic killing
-- statement:
--   At zero Laplace parameter conservativeness forces the initial cumulant to be identically zero. Evaluating the branching ODE at time zero forces the killing coefficient to vanish.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable

open MeasureTheory Set
open scoped ENNReal NNReal
open Kyprianou.Ch10
set_option autoImplicit false

/-- At Laplace parameter zero the extended transform detects finite mass.
If the law is conservative, the cumulant launched from zero vanishes and
its ODE at time zero forces the killing coefficient to vanish. -/

theorem Kyprianou.Ch10.Grey.conservative_no_killing {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hT : HasIdentifiedMechanism Y T) (hc : ConservativePopulation Y) :
    T.killing = 0 := by sorry
