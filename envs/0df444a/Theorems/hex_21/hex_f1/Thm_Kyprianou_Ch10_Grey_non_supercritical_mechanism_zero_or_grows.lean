-- Prove2me | Theorems.hex_21.hex_f1.Thm_Kyprianou_Ch10_Grey_non_supercritical_mechanism_zero_or_grows
-- name    : Kyprianou.Ch10.Grey.non_supercritical_mechanism_zero_or_grows
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:07:38.691413+00:00
-- url     : https://prove2.me/theorems/21f18a4d-8c6b-5c7e-9bce-fb86c08e9aae
-- title:
--   A non-supercritical non-killed mechanism is identically zero or grows
-- statement:
--   If some mechanism value is nonzero it is positive, and the convex secants provide a strictly positive linear lower bound on the tail.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)

theorem Kyprianou.Ch10.Grey.non_supercritical_mechanism_zero_or_grows (T : Mechanism.Parameters) (hk : T.killing = 0)
    (hn : ¬ SupercriticalMechanism (Mechanism.psi T)) :
    (∀ θ : Time, Mechanism.psi T θ = 0) ∨ MechanismGrows T := by sorry
