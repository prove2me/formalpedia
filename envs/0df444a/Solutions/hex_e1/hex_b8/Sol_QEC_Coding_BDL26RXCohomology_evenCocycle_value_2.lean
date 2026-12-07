-- Prove2me | solution 2 for QEC.Coding.BDL26RXCohomology.evenCocycle_value
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:14:30.551948+00:00
-- url     : https://prove2.me/submissions/c72063ed-0ae8-4766-a6fe-8bca5b1e08df

import Definitions.hex_71.hex_99.Def_QEC_Coding_FiniteAlternatingConstruction_RXCohomology_Equivalence
import Definitions.hex_87.hex_ae.Def_QEC_Coding_FiniteAlternatingConstruction_IndexedDecoder
import Definitions.hex_05.hex_52.Def_QEC_Coding_FiniteAlternatingConstruction_RXCohomology_Indexed
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RXCohomology
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26AlternatingCochain
open BDL26ReplacementCochainMaps
open BDL26RZMap1CoordinateBridge
open scoped Classical
universe u
theorem solution (S : OddScale) (k : Nat)
    (v : Cocycle (state S (2 * k)).presentation) :
    (evenCocycle S k v).1 = stepMap1 S (2 * k) v.1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
