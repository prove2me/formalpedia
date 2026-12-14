-- Prove2me | Theorems.hex_3c.hex_27.Thm_CatalyticNC2_memOf_livesOn
-- name    : CatalyticNC2.memOf_livesOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:37:12.424053+00:00
-- url     : https://prove2.me/theorems/3c2724c9-c77a-5d9f-9f3b-24a40557519d
-- title:
--   Masks read off the tape depend only on boundary states
-- statement:
--   Let a tape content and a layout be given, and consider the abstract memory stored on the tape. Then for every slab, level, gate and set $B$ of positions, the mask table of $B$ in that bank depends only on the states at the boundary cuts of $B$.
--
--   This holds because the address of a mask bit is computed from the states at the end cuts of the maximal intervals of $B$ only, and those end cuts are exactly the boundary cuts of $B$. It is the hypothesis under which the correctness theorem of the abstract algorithm applies to a memory read off a tape.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 5, Section 3, paragraph "Joint transition tables" (tables indexed by boundary states)

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_ca.hex_02.Def_CatalyticNC2_Algorithm
import Definitions.hex_55.hex_a5.Def_CatalyticNC2_Layout

namespace CatalyticNC2

theorem memOf_livesOn (ly : Layout) (cat : List Bool) (s j : ℕ) (g : Fin ly.G)
    (B : Finset (Fin (2 ^ (ly.b + 1) - 1))) :
    LivesOn (((memOf ly cat).bank s j).2 g B) B := by sorry

end CatalyticNC2
