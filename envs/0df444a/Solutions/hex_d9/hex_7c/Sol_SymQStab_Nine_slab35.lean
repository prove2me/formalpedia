-- Prove2me | solution 1 for SymQStab.Nine.slab35
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T13:15:48.915363+00:00
-- url     : https://prove2.me/submissions/38954c11-4914-4307-8be0-af2542caf253
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_ea.hex_f3.Thm_SymQStab_Nine_slab35SmallW1
import Theorems.hex_2d.hex_7a.Thm_SymQStab_Nine_slab35LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (17 / 20) (9 / 10) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab35SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab35LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
