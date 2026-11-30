-- Prove2me | solution 1 for Gleason.mem_of_clusterPt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:12.409802+00:00
-- url     : https://prove2.me/submissions/2438eb6e-ff0f-4814-90b3-3a5c3307cdc8

module
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real Filter Topology
open scoped Matrix InnerProductSpace
open Gleason
namespace Gleason
theorem _root_.solution {X : Type*} [TopologicalSpace X] {F : Filter X} {x : X} {K : Set X}
    (hx : ClusterPt x F) (hK : IsClosed K) (hF : F ≤ 𝓟 K) : x ∈ K := by
  have := hx.mono hF
  rwa [← mem_closure_iff_clusterPt, hK.closure_eq] at this
end Gleason
