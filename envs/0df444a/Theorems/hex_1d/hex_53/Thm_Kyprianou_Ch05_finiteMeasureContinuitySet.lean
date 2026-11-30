-- Prove2me | Theorems.hex_1d.hex_53.Thm_Kyprianou_Ch05_finiteMeasureContinuitySet
-- name    : Kyprianou.Ch05.finiteMeasureContinuitySet
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:00:32.258172+00:00
-- url     : https://prove2.me/theorems/1d532c12-b317-45af-986a-88a7f92efb87
-- title:
--   Weak convergence of finite real measures gives convergence on null-boundary sets
-- statement:
--   Weak convergence of finite real measures gives convergence on null-boundary sets
-- source:
--   Kyprianou (2006), Theorem 5.13, compact moment proof.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.finiteMeasureContinuitySet
    {I : Type} (l : Filter I) (N : I → FiniteMeasure Real) (R : FiniteMeasure Real)
    (h : Tendsto N l (nhds R)) (S : Set Real)
    (hnull : (R : Measure Real) (frontier S) = 0) :
    Tendsto (fun i => ((N i : Measure Real) S).toReal) l
      (nhds (((R : Measure Real) S).toReal)) := by sorry
