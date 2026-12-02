-- Prove2me | Theorems.hex_43.hex_99.Thm_Besicovitch_isCompact_connectedComponentIn
-- name    : Besicovitch.isCompact_connectedComponentIn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:09:25.317152+00:00
-- url     : https://prove2.me/theorems/43999926-3e73-5d05-91ae-a89b5860284f
-- title:
--   Besicovitch: is Compact connected Component In
-- statement:
--   A connected component cut out inside a compact set is compact.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Topology/ConnectedComponent.lean#L43-L50
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Topology/ConnectedComponent.lean#L43-L50

module
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Definitions.hex_42.hex_ed.Def_Besicovitch_Topology_ConnectedComponent
set_option autoImplicit false
@[expose] public section
public section
open Set
open Besicovitch

theorem Besicovitch.isCompact_connectedComponentIn {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (x : X) : IsCompact (connectedComponentIn K x) := by sorry
