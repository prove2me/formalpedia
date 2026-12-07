-- Prove2me | Theorems.hex_46.hex_67.Thm_Kyprianou_Ch10_Bridges_progeny_zero_rate_from_positive
-- name    : Kyprianou.Ch10.Bridges.progeny_zero_rate_from_positive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:41:09.990552+00:00
-- url     : https://prove2.me/theorems/4667c509-b506-5aa2-a0d6-1ad50ea42908
-- title:
--   The zero-rate total-progeny transform follows from positive rates
-- statement:
--   For finite progeny, the exponential discount tends to one; infinite progeny contributes zero at all positive rates. Dominated convergence and the right-inverse limit at the largest root identify the zero-rate law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows extendedProgenyLaplace)

theorem Kyprianou.Ch10.Bridges.progeny_zero_rate_from_positive {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Mass) (hZ : Measurable Z) (T : Mechanism.Parameters)
    (hkill : T.killing = 0) (hg : MechanismGrows T) (x : Time)
    (h : ∀ q : Time, 0 < q →
      (∫⁻ w, extendedProgenyLaplace q (Z w) ∂P) =
      Immigration.expNegExtended ((Progeny.rightInverse (Mechanism.psi T) q) * (x : Mass))) :
    (∫⁻ w, extendedProgenyLaplace 0 (Z w) ∂P) =
      Immigration.expNegExtended ((Progeny.rightInverse (Mechanism.psi T) 0) * (x : Mass)) := by sorry
