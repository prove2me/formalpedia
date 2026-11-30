-- Prove2me | solution 1 for Erdos274.HallRestriction.mem_fiberIndex_of_relIndex_eq_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:31:44.747888+00:00
-- url     : https://prove2.me/submissions/5b90097b-1553-4bb4-b3e2-1dc2efa50281

module
public import Definitions.hex_bf.hex_de.Def_Erdos274_ExactCovering_Counting_Volume
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Definitions.hex_26.hex_4f.Def_Erdos274_KnownCases_Solvable_HallRestriction
public import Theorems.hex_9a.hex_c1.Thm_Erdos274_HallRestriction_coset_inter_nonempty

set_option autoImplicit true
@[expose] public section
public section
universe u v
open Erdos274
open Erdos274.HallRestriction
open MulAction Finset
open scoped Pointwise
variable {G : Type u} [Group G]
variable {ι : Type v} [Fintype ι]
namespace Erdos274.HallRestriction
theorem _root_.solution [Finite G] (P : Group.ExactCovering G ι)
    {K : Subgroup G} {j : ι} (h : (P.parts j).relIndex K = (P.parts j).index) (x : G) :
    ((P.reps j • (P.parts j : Set G)) ∩ (x • (K : Set G))).Nonempty :=
  coset_inter_nonempty h _ _
end Erdos274.HallRestriction
