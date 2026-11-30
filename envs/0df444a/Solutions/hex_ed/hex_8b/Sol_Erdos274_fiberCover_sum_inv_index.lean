-- Prove2me | solution 1 for Erdos274.fiberCover_sum_inv_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:47.429464+00:00
-- url     : https://prove2.me/submissions/9baa321b-fce3-4898-8324-b192e035e3fe

module
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
public import Definitions.hex_c0.hex_56.Def_Erdos274_ExactCovering_Fibers
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Definitions.hex_bf.hex_de.Def_Erdos274_ExactCovering_Counting_Volume
public import Theorems.hex_3d.hex_40.Thm_Erdos274_exactCovering_sum_inv_index

set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
namespace Erdos274
theorem _root_.solution {G : Type u} [Group G]
    {ι : Type v} [Fintype ι] (P : Group.ExactCovering G ι)
    (N : Subgroup G) (x : G) :
    ∑ i : P.FiberIndex N x, ((P.fiberPart (x := x) N i).index : ℚ)⁻¹ = 1 :=
  exactCovering_sum_inv_index (P.fiberCover N x)
end Erdos274
