-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_15_7_2_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T16:31:28.821379+00:00
-- url     : https://prove2.me/submissions/b819d3f4-b71a-4172-aac4-710c6296163f

import Definitions.hex_86.hex_ac.Def_RNotes_P2M_PartI_lemma_15_7_2_a_aux_d2
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_af.hex_70.Def_RamanujanLostNotebook_PartI_ch15_ch15Q15
import Definitions.hex_4c.hex_05.Def_RamanujanLostNotebook_PartI_ch15_ch15R15
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib
import Definitions.hex_a1.hex_0b.Def_RNotes_P2M_PartI_lemma_15_7_2_a_aux

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_15_7_2_b`

Title: Second order-fifteen rational quotient identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Lemma 15.7.2, p. 349, unnumbered.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ch15Q15 q + 125 / ch15Q15 q = ch15R15 q ^ 3 + 6 * ch15R15 q ^ 2 + 15 * ch15R15 q - 4 + 9 / ch15R15 q := by
  change
    (RNotes.PartI.Chapter15.f (q ^ 3) / RNotes.PartI.Chapter15.f (q ^ 15)) ^ 6 / q ^ 3 +
        125 / ((RNotes.PartI.Chapter15.f (q ^ 3) /
          RNotes.PartI.Chapter15.f (q ^ 15)) ^ 6 / q ^ 3) =
      ((RNotes.PartI.Chapter15.f q * RNotes.PartI.Chapter15.f (q ^ 5) /
          (RNotes.PartI.Chapter15.f (q ^ 3) *
            RNotes.PartI.Chapter15.f (q ^ 15))) ^ 2 / q) ^ 3 +
        6 * ((RNotes.PartI.Chapter15.f q * RNotes.PartI.Chapter15.f (q ^ 5) /
          (RNotes.PartI.Chapter15.f (q ^ 3) *
            RNotes.PartI.Chapter15.f (q ^ 15))) ^ 2 / q) ^ 2 +
        15 * ((RNotes.PartI.Chapter15.f q * RNotes.PartI.Chapter15.f (q ^ 5) /
          (RNotes.PartI.Chapter15.f (q ^ 3) *
            RNotes.PartI.Chapter15.f (q ^ 15))) ^ 2 / q) - 4 +
        9 / ((RNotes.PartI.Chapter15.f q * RNotes.PartI.Chapter15.f (q ^ 5) /
          (RNotes.PartI.Chapter15.f (q ^ 3) *
            RNotes.PartI.Chapter15.f (q ^ 15))) ^ 2 / q)
  exact RNotes.P2M.PartI.Lemma1572AAux.product_identity_b q ⟨hq0,hq1⟩
