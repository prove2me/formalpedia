-- Prove2me | solution 1 for SymQStab.Nine.slab11
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:11:22.308431+00:00
-- url     : https://prove2.me/submissions/53b2fd6c-5f3a-48de-b5d6-c06f9b959c66
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_b0.hex_ff.Thm_SymQStab_Nine_slab11SmallW1
import Theorems.hex_05.hex_fe.Thm_SymQStab_Nine_slab11LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (141 / 250) (143 / 250) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab11SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab11LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
