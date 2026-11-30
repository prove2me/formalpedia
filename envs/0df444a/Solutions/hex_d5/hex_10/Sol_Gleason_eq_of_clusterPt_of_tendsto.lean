-- Prove2me | solution 1 for Gleason.eq_of_clusterPt_of_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:12.901636+00:00
-- url     : https://prove2.me/submissions/a597f2ec-f3d2-4757-a6a2-04748dc7d723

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
theorem _root_.solution {X : Type*} [TopologicalSpace X] [T2Space X] {ι : Type*}
    {l : Filter ι} {u : ι → X} {x y : X} (hx : ClusterPt x (map u l))
    (hy : Tendsto u l (𝓝 y)) : x = y :=
  eq_of_nhds_neBot (hx.mono hy)
end Gleason
