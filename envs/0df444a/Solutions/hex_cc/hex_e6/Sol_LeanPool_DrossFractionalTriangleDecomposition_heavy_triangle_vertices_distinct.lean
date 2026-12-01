-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.heavy_triangle_vertices_distinct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:31:54.616868+00:00
-- url     : https://prove2.me/submissions/deea0170-8599-4a99-91e5-b9a59c2fc852

module
public import Definitions.hex_fe.hex_a5.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_NoHeavyTriangle
public import Aesop
public import Definitions.hex_23.hex_c4.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingGeometry

set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*}
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    u ≠ v ∧ u ≠ w ∧ v ≠ w :=
  ⟨huv.ne, huw.ne, hvw.ne⟩
end LeanPool.DrossFractionalTriangleDecomposition
