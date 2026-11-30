-- Prove2me | solution 1 for QEC.Coding.BDL26GraphQuantitativeBounds.parentNeighbors_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T04:47:04.859321+00:00
-- url     : https://prove2.me/submissions/3ac0abfa-9f22-4a46-b587-f5787be8b110

import Definitions.hex_d4.hex_c3.Def_QEC_Coding_FiniteAlternatingConstruction_QuantitativeBounds
import Definitions.hex_a2.hex_f0.Def_QEC_Coding_FiniteAlternatingConstruction_BoundedValenceSuccessors
import Definitions.hex_cd.hex_d9.Def_QEC_Coding_FiniteAlternatingConstruction_ReplacementSupport
import Definitions.hex_16.hex_64.Def_QEC_Coding_FiniteAlternatingConstruction_GraphQuantitativeBounds
import Theorems.hex_17.hex_ec.Thm_QEC_Locality_BGKLSeparatorTree_IsNode_trans
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26GraphQuantitativeBounds
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26QuantitativeBounds BDL26BoundedValence
open BDL26FiniteAlternatingCore BDL26RXLocalReplacement
open scoped BigOperators Classical
namespace QEC.Coding.BDL26GraphQuantitativeBounds
theorem _root_.solution (S : OddScale) (n : Nat)
    (v : GraphVertex S (n+1)) :
    Subsingleton {u : GraphVertex S n // v ∈ localRegion S n u} where
  allEq := by
    intro u w
    apply Subtype.ext
    exact Option.some.inj
      (((parent_mem_iff S n u.1 v).mpr u.2).symm.trans
        ((parent_mem_iff S n w.1 v).mpr w.2))
end QEC.Coding.BDL26GraphQuantitativeBounds
