-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_3_3_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:56:07.292095+00:00
-- url     : https://prove2.me/submissions/a7f76ce1-e13f-4121-a55c-db26d76aeb8a

import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_44.hex_f8.Def_RNotes_P2M_PartII_entry_3_3_2_aux
import Definitions.hex_49.hex_09.Def_RNotes_PartII_Chapter03_Entry_3_3_2
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_3_3_2`

Title: Lambert tails for a four-product quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.3.2, p. 57, eq. (3.3.3).
Follows from: only in part, from `RNotes.PartII.Chapter03.Entry_3_3_2.correctedIdentity`. rnote proves the identity for a != 0, b != 0 with norm a < 1, norm b < 1 and denominator admissibility. The node does not require a, b nonzero.
Difference: Summability is derived inside the proof (positiveTerm_summable) and not exported.
Difference: The node's finite-nonvanishing hypothesis is equivalent to rnote's DenominatorAdmissible.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a b u : ℂ)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hu : u ≠ 0)
    (hfin : ∀ n : ℕ, u + (a * b) ^ (n + 1) ≠ 0 ∧ 1 + u * (a * b) ^ (n + 1) ≠ 0)
    (hinf : qPochInf a (a * b) * qPochInf b (a * b) * qPochInf (-u * (a * b)) (a * b) * qPochInf (-(a * b) / u) (a * b) ≠ 0) :
    Summable (fun n : ℕ => (((a ^ (n+1)) / (u + ((a * b) ^ (n+1)))) + ((b ^ (n+1)) / ((1 : ℂ) + (u * ((a * b) ^ (n+1))))))) ∧
    ((((qPochInf ((-a) / u) (a * b)) * (qPochInf ((-b) * u) (a * b))) * ((qPochInf (a * b) (a * b)) ^ (2))) / ((((qPochInf a (a * b)) * (qPochInf b (a * b))) * (qPochInf ((-u) * (a * b)) (a * b))) * (qPochInf ((-(a * b)) / u) (a * b)))) =
      ((1 : ℂ) + ((u + (1 : ℂ)) * (∑' n : ℕ, (((a ^ (n+1)) / (u + ((a * b) ^ (n+1)))) + ((b ^ (n+1)) / ((1 : ℂ) + (u * ((a * b) ^ (n+1))))))))) := by
  by_cases ha0 : a = 0
  · subst a
    exact statement_a_zero b u hb hu hfin hinf
  · by_cases hb0 : b = 0
    · subst b
      exact statement_b_zero a u ha hu hfin hinf
    · by_cases hu1 : u = -1
      · subst u
        exact statement_u_neg_one a b ha hb hfin hinf
      · have hu1' : u + 1 ≠ 0 := by
          intro h
          apply hu1
          rw [add_eq_zero_iff_eq_neg] at h
          exact h
        exact statement_nonzero_332 a b u ha hb ha0 hb0 hu hu1' hfin hinf
