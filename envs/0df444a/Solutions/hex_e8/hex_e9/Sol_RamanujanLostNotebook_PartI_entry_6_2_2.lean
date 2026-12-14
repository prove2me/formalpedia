-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_6_2_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T06:52:40.316484+00:00
-- url     : https://prove2.me/submissions/551c6984-28a2-41fb-b707-2b68342ddb33

import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_67.hex_7c.Def_RamanujanLostNotebook_PartI_ch06_ch6P
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_a7.hex_92.Def_RNotes_P2M_PartI_entry_6_2_2_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_2_2`

Title: Symmetry of the normalized G series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.2.2, p. 146, eq. (6.2.8)–(6.2.9).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b l q : ℂ) (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) (ha : ∀ k : ℕ, 1 + a * q ^ (k + 1) ≠ 0) :
    Summable (ch6Term a b l q) ∧
    Summable (ch6Term b a l q) ∧
    ch6P a b l q = ch6P b a l q := by
  exact m622_main a b l q hq hb ha
