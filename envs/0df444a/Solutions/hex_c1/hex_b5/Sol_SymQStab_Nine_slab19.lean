-- Prove2me | solution 1 for SymQStab.Nine.slab19
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:11:29.584111+00:00
-- url     : https://prove2.me/submissions/2b4cf6e4-27ca-4a5e-9c41-bd8b45066309
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_bd.hex_9d.Thm_SymQStab_Nine_slab19SmallW1
import Theorems.hex_56.hex_c3.Thm_SymQStab_Nine_slab19LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (629 / 1000) (637 / 1000) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab19SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab19LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
