-- Prove2me | solution 1 for Convexity.StdSimplex.coordinates_homeomorphFreeCoords
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:02:57.261688+00:00
-- url     : https://prove2.me/submissions/b883b503-7d6a-460b-bc7f-e7fa797c042b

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
theorem _root_.solution (i : ι)
    (x : stdSimplexFreeCoords (R := ℝ) i) :
    coordinates (homeomorphFreeCoords i x) = stdSimplexCoordMap i x.1 := rfl
end Convexity.StdSimplex
