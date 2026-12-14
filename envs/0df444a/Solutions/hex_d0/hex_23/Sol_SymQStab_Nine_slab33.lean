-- Prove2me | solution 1 for SymQStab.Nine.slab33
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:12:01.500573+00:00
-- url     : https://prove2.me/submissions/b191f67b-cf35-4328-bc58-52a10ef411e8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_1b.hex_ac.Thm_SymQStab_Nine_slab33SmallW1
import Theorems.hex_51.hex_01.Thm_SymQStab_Nine_slab33LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (4 / 5) (41 / 50) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab33SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab33LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
