-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_3_5_5_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:58:00.712129+00:00
-- url     : https://prove2.me/submissions/ceed50af-6a94-4878-b6bb-494e138fd043

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_3d.hex_cd.Def_RNotes_P2M_PartII_entry_3_5_5_b_aux
import Definitions.hex_41.hex_94.Def_RNotes_PartII_Chapter03_Entry_3_5_5
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_3_5_5_b`

Title: Modulus-seven theta representation 5b.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.5.5, p. 72, eq. (3.5.15).
Follows from: `RNotes.PartII.Chapter03.Entry_3_5_5.secondStatement_proof`. rnote proves the theta-quotient-to-product identity on norm q < 1; the theta numerator is theta(q^8,q^13) - q^2 theta(q,q^20) and the product side is (q^7;q^7) theta(-q^3,-q^4) / ((q^2;q^2) theta(q^2,q^5)), as in the node.
Difference: Summability of the source terms is not exported.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((((-1 : ℂ) ^ (n)) * (q ^ (n^2+2*n))) / ((qPoch (q ^ (4)) (q ^ (4)) (n)) * (qPoch (-q) (q ^ (2)) (n))))) ∧
    (∑' n : ℕ, ((((-1 : ℂ) ^ (n)) * (q ^ (n^2+2*n))) / ((qPoch (q ^ (4)) (q ^ (4)) (n)) * (qPoch (-q) (q ^ (2)) (n))))) =
      (((qPochInf (q ^ (7)) (q ^ (7))) * (ramanujanTheta (-(q ^ (3))) (-(q ^ (4))))) / ((qPochInf (q ^ (2)) (q ^ (2))) * (ramanujanTheta (q ^ (2)) (q ^ (5))))) := by
  exact ⟨source_summable_355 q hq, identity_355b q hq⟩
