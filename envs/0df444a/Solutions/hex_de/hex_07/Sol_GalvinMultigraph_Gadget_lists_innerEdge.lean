-- Prove2me | solution 1 for GalvinMultigraph.Gadget.lists_innerEdge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T00:42:03.47626+00:00
-- url     : https://prove2.me/submissions/c9b8fed0-156d-4fc7-9093-ec145b28c336

module
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Definitions.hex_7a.hex_6c.Def_GalvinMultigraph_Gadget
public import Theorems.hex_b0.hex_89.Thm_GalvinMultigraph_Gadget_lists_aEdge
public import Theorems.hex_b6.hex_33.Thm_GalvinMultigraph_Gadget_lists_bEdge
attribute [local simp] GalvinMultigraph.Gadget.lists_aEdge
attribute [local simp] GalvinMultigraph.Gadget.lists_bEdge

set_option autoImplicit true
@[expose] public section
public section
open GalvinMultigraph GalvinMultigraph.Gadget
open Finset SimpleGraph
variable {A B E Color : Type*} {k : ℕ} [NeZero k]
namespace GalvinMultigraph.Gadget
theorem _root_.solution (a : E → A) (b : E → B) (P : E → Finset Color)
    (e : E) (i j : Fin k) (h : i ≠ 0 ∨ j ≠ 0) :
    lists a b P (innerEdge a b e i j h) = P e := by
  classical
  simp [lists, innerEdge, tag, tagList, Sym2.lift_mk]
end GalvinMultigraph.Gadget
