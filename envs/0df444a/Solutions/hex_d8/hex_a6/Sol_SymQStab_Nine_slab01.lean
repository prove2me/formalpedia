-- Prove2me | solution 1 for SymQStab.Nine.slab01
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T13:15:42.562499+00:00
-- url     : https://prove2.me/submissions/de38224b-8199-4f70-90ad-36b4012f3582
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_1a.hex_c1.Thm_SymQStab_Nine_slab01SmallW1
import Theorems.hex_32.hex_c3.Thm_SymQStab_Nine_slab01LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (1 / 4) (17 / 50) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab01SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab01LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
