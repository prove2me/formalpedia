-- Prove2me | Theorems.hex_0b.hex_b4.Thm_Kyprianou_Ch10_LampertiRepair_branching_mechanism_quadratic_upper
-- name    : Kyprianou.Ch10.LampertiRepair.branching_mechanism_quadratic_upper
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:21:48.789673+00:00
-- url     : https://prove2.me/theorems/0bb47472-1e0e-5343-8b7e-8bc8245a6768
-- title:
--   The branching mechanism has a global quadratic upper bound
-- statement:
--   The small-jump exponential remainder is at most half the squared jump argument; large-jump terms are nonpositive and bounded in magnitude. The prescribed Lévy integrability yields a uniform polynomial majorant.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.branching_mechanism_quadratic_upper (T : Mechanism.Parameters) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Time, Mechanism.psi T q ≤ C * (1 + (q : ℝ)^2) := by sorry
