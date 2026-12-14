-- Prove2me | solution 1 for SymQStab.Nine.slab10
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:11:21.39591+00:00
-- url     : https://prove2.me/submissions/b0b78c9f-f583-4182-9261-255670ba4c63
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_8e.hex_3c.Thm_SymQStab_Nine_slab10SmallW1
import Theorems.hex_4c.hex_f1.Thm_SymQStab_Nine_slab10LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (139 / 250) (141 / 250) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab10SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab10LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
