-- Prove2me | Theorems.hex_39.hex_f6.Thm_PalomarSnapshot_osgood
-- name    : PalomarSnapshot.osgood
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:34:37.360814+00:00
-- url     : https://prove2.me/theorems/39f6c4f8-02a2-538f-9dd5-801196dfb81e
-- title:
--   Palomar Snapshot: osgood
-- statement:
--   Joint continuity and separate holomorphy imply joint analyticity (not Hartogs without continuity).
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L80-L84
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L80-L84

import Definitions.hex_e2.hex_25.Def_Pochhammer
import Definitions.hex_fd.hex_23.Def_SeveralComplexVariables
import Definitions.hex_2d.hex_f1.Def_StdSimplexMeasure
import Definitions.hex_d5.hex_75.Def_Dirichlet
import Definitions.hex_1c.hex_bd.Def_Carlson
import Definitions.hex_66.hex_31.Def_PalomarSnapshot_Solution
set_option autoImplicit true
open Complex MeasureTheory Set
open scoped Classical Topology Matrix
noncomputable section
open PalomarSnapshot
variable {ι : Type*} [Fintype ι]

theorem PalomarSnapshot.osgood {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (ι → ℂ)} {f : (ι → ℂ) → F} (hU : IsOpen U) (hc : ContinuousOn f U)
    (hf : ∀ z ∈ U, ∀ i, AnalyticAt ℂ (fun w => f (Function.update z i w)) (z i)) :
    AnalyticOnNhd ℂ f U := by sorry
