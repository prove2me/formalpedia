-- Prove2me | solution 1 for Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:10:01.942184+00:00
-- url     : https://prove2.me/submissions/990a067b-45df-49c1-b1cd-bce0049aac8c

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
open Convexity Convexity.StdSimplex
namespace Convexity.StdSimplex
theorem _root_.solution (i : ι) (s : StdSimplex ℝ ι) :
    ((homeomorphFreeCoords i).symm s : {j : ι // j ≠ i} → ℝ) =
      stdSimplexCoordProj i (coordinates s) := rfl
end Convexity.StdSimplex
