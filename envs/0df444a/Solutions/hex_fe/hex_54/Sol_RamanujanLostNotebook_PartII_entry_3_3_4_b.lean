-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_3_3_4_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:56:26.055015+00:00
-- url     : https://prove2.me/submissions/baba1804-96e3-4f71-aa5b-7cfe639af4b5

import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_a5.hex_b9.Def_RNotes_P2M_PartII_entry_3_3_4_b_aux
import Definitions.hex_da.hex_71.Def_RNotes_PartII_Chapter03_Entry_3_3_4
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_3_3_4_b`

Title: Cubic theta quotient as accelerated Lambert difference.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.3.4, p. 57, eq. (3.3.8).
Follows from: `RNotes.PartII.Chapter03.Entry_3_3_4.sourceIdentity`. rnote proves the Lambert-to-quadratic-series equalities (a conjunction of the printed equations 3.3.7 and 3.3.8) for norm q < 1; lambertSeries_eq_quadraticSeries gives the tsum equality.
Difference: Individual summability of the quadratic series is not exported; only lambertKernel_summable and a combined summability inside lambert_dissection exist.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((((1 : ℂ) + (q ^ (3*n+1))) / ((1 : ℂ) - (q ^ (3*n+1)))) * (q ^ (3*n^2+2*n)))) ∧
    Summable (fun n : ℕ => ((((1 : ℂ) + (q ^ (3*n+2))) / ((1 : ℂ) - (q ^ (3*n+2)))) * (q ^ (3*n^2+4*n+1)))) ∧
    ((∑' n : ℕ, ((((1 : ℂ) + (q ^ (3*n+1))) / ((1 : ℂ) - (q ^ (3*n+1)))) * (q ^ (3*n^2+2*n)))) - (∑' n : ℕ, ((((1 : ℂ) + (q ^ (3*n+2))) / ((1 : ℂ) - (q ^ (3*n+2)))) * (q ^ (3*n^2+4*n+1))))) =
      (((qPochInf (q ^ (3)) (q ^ (3))) ^ (3)) / (qPochInf q q)) := by
  exact ⟨first_quad_summable_334 q hq, second_quad_summable_334 q hq,
    identity_334b q hq⟩
