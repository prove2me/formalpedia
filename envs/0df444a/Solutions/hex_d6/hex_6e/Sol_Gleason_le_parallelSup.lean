-- Prove2me | solution 1 for Gleason.le_parallelSup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:41:26.573705+00:00
-- url     : https://prove2.me/submissions/ac1ecd97-c3c3-4abf-b1d8-06ce8d1cb841

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Theorems.hex_e8.hex_fd.Thm_Gleason_mem_parallelValues
public import Theorems.hex_7d.hex_8b.Thm_Gleason_bddAbove_parallelValues

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
variable {p : EuclideanSpace ℝ (Fin 3)} {f : EuclideanSpace ℝ (Fin 3) → ℝ} {l : ℝ}
namespace Gleason
theorem _root_.solution (h1 : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ 1)
    {s : EuclideanSpace ℝ (Fin 3)} (hs : s ∈ northern p) :
    f s ≤ parallelSup p f (latitude p s) :=
  le_csSup (bddAbove_parallelValues h1) (mem_parallelValues hs)
end Gleason
