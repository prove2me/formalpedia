-- Prove2me | Theorems.hex_44.hex_66.Thm_CatalyticNC2_cat_eq_of_memOf_eq
-- name    : CatalyticNC2.cat_eq_of_memOf_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:37:26.506464+00:00
-- url     : https://prove2.me/theorems/4466f541-8678-559c-96f1-ca5a69b64b69
-- title:
--   A tape is determined by its stored memory and its unused cells
-- statement:
--   Let two tape contents of the same length be given, and a layout. Suppose the abstract memories stored on them have the same buffers and the same banks, and the two tapes agree on every cell that the layout does not use. Then the two tapes are equal.
--
--   This is how exact restoration of the catalytic tape is derived from restoration of the abstract memory: after the algorithm has run twice the stored memory is the original one, the unused cells were never touched, and so the tape is the original tape.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 8, Section 4, paragraph "Exact restoration in 4d - 4 calls" (restoration of the tape from restoration of the banks)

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

theorem cat_eq_of_memOf_eq (ly : Layout) (cat cat' : List Bool)
    (hbuf : (memOf ly cat).buf = (memOf ly cat').buf)
    (hbank : (memOf ly cat).bank = (memOf ly cat').bank)
    (hframe : ∀ a, ¬ ly.Used a → cat.getD a false = cat'.getD a false)
    (hlen : cat.length = cat'.length) :
    cat = cat' := by sorry

end CatalyticNC2
