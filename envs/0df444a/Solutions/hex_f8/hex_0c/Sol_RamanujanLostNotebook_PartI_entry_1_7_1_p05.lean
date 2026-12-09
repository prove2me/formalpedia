-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_7_1_p05
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-09T06:33:59.324928+00:00
-- url     : https://prove2.me/submissions/6d69e84f-9d7c-42cc-85e7-b88b54070e35

import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_a8.hex_68.Def_RNotes_P2M_PartI_entry_1_7_1_p05_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_7_1_p05`

Title: Theta refinement 5.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.7.1, p. 28, eq. (v).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    ((thetaPsi ((q ^ 2))) + (q * (thetaPsi ((q ^ 10))))) = ((eulerF ((q ^ 10))) / ((((qPochInf (q) ((q ^ 10))) * (qPochInf ((-(q ^ 3))) ((q ^ 10)))) * (qPochInf ((-(q ^ 7))) ((q ^ 10)))) * (qPochInf ((q ^ 9)) ((q ^ 10))))) := by
  rw [p71_qPochInf_eq, p71_qPochInf_eq, p71_qPochInf_eq, p71_qPochInf_eq]
  unfold eulerF
  rw [p71_qPochInf_eq]
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [p71_thetaPsi_zero]
  · have hden : (RNotes.qPochhammerInfinity q (q ^ 10) *
        RNotes.qPochhammerInfinity (-(q ^ 3)) (q ^ 10) *
        RNotes.qPochhammerInfinity (-(q ^ 7)) (q ^ 10) *
        RNotes.qPochhammerInfinity (q ^ 9) (q ^ 10)) ≠ 0 := by
      apply mul_ne_zero
      apply mul_ne_zero
      apply mul_ne_zero
      · simpa [pow_one] using p71_qPoch_ne q hq0 hq 1 10 (by norm_num) (by norm_num)
      · exact p71_qPoch_neg_ne q hq0 hq 3 10 (by norm_num) (by norm_num)
      · exact p71_qPoch_neg_ne q hq0 hq 7 10 (by norm_num) (by norm_num)
      · exact p71_qPoch_ne q hq0 hq 9 10 (by norm_num) (by norm_num)
    rw [eq_div_iff hden]
    simpa [pow_one] using p71_cross_v q hq
