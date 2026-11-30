-- Prove2me | Theorems.hex_20.hex_1d.Thm_stdSimplexAggregate_mem_stdSimplex
-- name    : stdSimplexAggregate_mem_stdSimplex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:02:38.183442+00:00
-- url     : https://prove2.me/theorems/201d8c35-022a-49bd-a438-2f32a59eebae
-- title:
--   std Simplex Aggregate mem std Simplex: std Simplex Aggregate mem std Simplex
-- statement:
--   Coordinate aggregation sends the coordinate realization of the standard simplex on `ι`
--   into the coordinate realization on `κ`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/CoordinateRealization.lean#L84-L92
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/CoordinateRealization.lean#L84-L92

module
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Definitions.hex_33.hex_14.Def_StdSimplexMeasure_Aggregation
public import Definitions.hex_83.hex_fe.Def_StdSimplexMeasure_Coordinates
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable {ι : Type*} [Fintype ι]
variable {R : Type*}
open scoped Classical
variable [CommRing R] [PartialOrder R] [IsOrderedRing R]

theorem stdSimplexAggregate_mem_stdSimplex {κ : Type*} [Fintype κ]
    {f : ι → κ} {u : ι → R} (hu : u ∈ Convexity.StdSimplex.coordinateSet R ι) :
    stdSimplexAggregate f u ∈ Convexity.StdSimplex.coordinateSet R κ := by sorry
