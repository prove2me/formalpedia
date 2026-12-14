-- Prove2me | solution 1 for SymQStab.Nine.slab05
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:11:16.389552+00:00
-- url     : https://prove2.me/submissions/41553297-9a30-4402-b9fb-e78fd1ff27fe
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_c4.hex_d1.Thm_SymQStab_Nine_slab05SmallW1
import Theorems.hex_88.hex_6a.Thm_SymQStab_Nine_slab05LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (99 / 200) (257 / 500) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab05SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab05LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
