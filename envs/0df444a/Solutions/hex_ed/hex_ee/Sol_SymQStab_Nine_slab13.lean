-- Prove2me | solution 1 for SymQStab.Nine.slab13
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:11:24.057106+00:00
-- url     : https://prove2.me/submissions/440d308b-b713-43f9-810c-f44e56cd1315
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_ad.hex_df.Thm_SymQStab_Nine_slab13SmallW1
import Theorems.hex_9d.hex_9c.Thm_SymQStab_Nine_slab13LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (29 / 50) (147 / 250) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab13SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab13LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
