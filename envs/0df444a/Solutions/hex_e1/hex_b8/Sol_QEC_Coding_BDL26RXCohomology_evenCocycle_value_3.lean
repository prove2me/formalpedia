-- Prove2me | solution 3 for QEC.Coding.BDL26RXCohomology.evenCocycle_value
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:50:47.178483+00:00
-- url     : https://prove2.me/submissions/3c95bcc8-fd74-48e2-87ee-93e760893a54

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold evenCocycle; try unfold stepMap1; first | rfl | ring | abel | norm_num | simp_all | grind)
