-- Prove2me | solution 1 for SymQStab.Nine.slab03
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:11:14.480487+00:00
-- url     : https://prove2.me/submissions/5df5887a-c8b4-44a5-b2ae-ed0bbd2ede0e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_27.hex_51.Thm_SymQStab_Nine_slab03SmallW1
import Theorems.hex_14.hex_1e.Thm_SymQStab_Nine_slab03LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (2 / 5) (93 / 200) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab03SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab03LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
