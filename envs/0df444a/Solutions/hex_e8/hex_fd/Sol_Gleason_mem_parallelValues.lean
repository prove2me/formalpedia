-- Prove2me | solution 1 for Gleason.mem_parallelValues
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:34:36.074952+00:00
-- url     : https://prove2.me/submissions/6b3698d1-0793-4ebc-8665-9818860ad6b3

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
variable {p : EuclideanSpace ℝ (Fin 3)} {f : EuclideanSpace ℝ (Fin 3) → ℝ} {l : ℝ}
namespace Gleason
theorem _root_.solution {s : EuclideanSpace ℝ (Fin 3)} (hs : s ∈ northern p) :
    f s ∈ parallelValues p f (latitude p s) :=
  ⟨s, ⟨hs, rfl⟩, rfl⟩
end Gleason
