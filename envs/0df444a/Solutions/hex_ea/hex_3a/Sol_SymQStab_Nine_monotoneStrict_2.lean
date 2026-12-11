-- Prove2me | solution 2 for SymQStab.Nine.monotoneStrict
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:31:48.811373+00:00
-- url     : https://prove2.me/submissions/cb8cc26c-4d7e-421d-83bc-1c655df901d3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_0b.hex_dc.Thm_SymQStab_Nine_interiorAssembly
import Theorems.hex_f7.hex_98.Thm_SymQStab_Nine_slabTransitivity
import Theorems.hex_e1.hex_17.Thm_SymQStab_Nine_slabCover
import Theorems.hex_49.hex_05.Thm_SymQStab_Nine_exteriorStrict

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution :
    MonotoneQ9Strict := by
  intro N g ρ hbal hbool hmono hnd hρ0 hρ1
  have hint : InteriorStrict :=
    SymQStab.Nine.interiorAssembly SymQStab.Nine.slabCover SymQStab.Nine.slabTransitivity
  by_cases h1 : ρ < 3 / 20
  · exact SymQStab.Nine.exteriorStrict N g ρ hbal hbool hmono hnd hρ0 hρ1 (Or.inl h1)
  · by_cases h2 : 15 / 16 < ρ
    · exact SymQStab.Nine.exteriorStrict N g ρ hbal hbool hmono hnd hρ0 hρ1 (Or.inr h2)
    · exact hint N g ρ hbal hbool hmono hnd (not_lt.mp h1) (not_lt.mp h2)
