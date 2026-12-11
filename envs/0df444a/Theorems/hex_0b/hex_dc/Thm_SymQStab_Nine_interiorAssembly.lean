-- Prove2me | Theorems.hex_0b.hex_dc.Thm_SymQStab_Nine_interiorAssembly
-- name    : SymQStab.Nine.interiorAssembly
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T00:24:53.787122+00:00
-- url     : https://prove2.me/theorems/0bdcec70-ab27-53e5-8fb3-6e5a6d32a2e6
-- title:
--   The 37-slab interior assembly for the strict q = 9 inequality
-- statement:
--   ## The 37-slab interior assembly (Section 4.11)
--
--   If every slab of the interior partition is certified, and the slab gluing is available, then the strict $q = 9$ inequality holds throughout the interior interval.
--
--   The interior partition is the explicit list of $37$ consecutive rational correlation intervals covering $[3/20, 15/16]$, exactly as in the manuscript's interior cover. The gluing principle is that if the strict inequality holds on $[a,b]$ and on $[b,c]$ then it holds on $[a,c]$, since a monotone function's correlation slice falls into one of the two pieces.
--
--   *Formalization Note.* The children of this card are the 37 slab cards SymQStab.Nine.slab00 through SymQStab.Nine.slab36.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.interiorAssembly :
    SlabCover → SlabTransitivity → InteriorStrict := by
  sorry
