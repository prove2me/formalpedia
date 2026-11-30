-- Prove2me | Theorems.hex_03.hex_d5.Thm_Convexity_StdSimplex_ae_mem_positiveInterior
-- name    : Convexity.StdSimplex.ae_mem_positiveInterior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:59:05.672037+00:00
-- url     : https://prove2.me/theorems/03d5cc75-46ff-4044-8bac-720301657622
-- title:
--   Std Simplex: ae mem positive Interior
-- statement:
--   Almost every intrinsic point has strictly positive coordinates.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Interior.lean#L96-L100
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Interior.lean#L96-L100

module
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Definitions.hex_74.hex_f3.Def_StdSimplexMeasure_IntrinsicMeasure
public import Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Convexity Convexity.StdSimplex
variable {ι : Type*} [Fintype ι]

theorem Convexity.StdSimplex.ae_mem_positiveInterior : ∀ᵐ s ∂(coordinateMeasure (ι := ι)), s ∈ positiveInterior := by sorry
