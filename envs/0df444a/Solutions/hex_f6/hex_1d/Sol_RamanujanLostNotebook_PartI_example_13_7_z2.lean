-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.example_13_7_z2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T03:38:30.279805+00:00
-- url     : https://prove2.me/submissions/f2ff46d1-a2e2-4030-8a22-090300c34df9

import Definitions.hex_00.hex_fd.Def_RNotes_P2M_PartI_example_13_7_z2_aux
import Definitions.hex_96.hex_52.Def_RamanujanLostNotebook_PartI_ch13_ch13KInf
import Definitions.hex_4e.hex_37.Def_RamanujanLostNotebook_PartI_ch13_ch13KInfRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.example_13_7_z2`

Title: Normalized small-zero expansion 2.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Section 13.7, p. 297, unnumbered small-zero display 2.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun q : ℝ => -q ^ 4 * ch13KInfRoot q 2 - ((1 : ℝ) * q ^ 0 + (-1 : ℝ) * q ^ 2 + (1 : ℝ) * q ^ 3 + (-2 : ℝ) * q ^ 4 + (4 : ℝ) * q ^ 5 + (-7 : ℝ) * q ^ 6 + (11 : ℝ) * q ^ 7 + (-18 : ℝ) * q ^ 8 + (33 : ℝ) * q ^ 9))
      (fun q : ℝ => q ^ 10) := by
  let P : Polynomial ℝ := 1 - Polynomial.X^2 + Polynomial.X^3 - 2*Polynomial.X^4 + 4*Polynomial.X^5 - 7*Polynomial.X^6 + 11*Polynomial.X^7 - 18*Polynomial.X^8 + 33*Polynomial.X^9
  have hP0 : P.eval 0 = 1 := by simp [P]
  have hdiv : ∃ W : Polynomial ℝ, ∀ q, H137 q 2 5 (P.eval q) = q^10 * W.eval q := by
    let W : Polynomial ℝ :=
      65 - 134*Polynomial.X + 34*Polynomial.X^2 - 67*Polynomial.X^3 + 293*Polynomial.X^4
      - 509*Polynomial.X^5 + 1262*Polynomial.X^6 - 2412*Polynomial.X^7 + 3521*Polynomial.X^8
      - 4736*Polynomial.X^9 + 8796*Polynomial.X^10 - 15741*Polynomial.X^11 + 17544*Polynomial.X^12
      - 17342*Polynomial.X^13 + 13582*Polynomial.X^14 + 1821*Polynomial.X^15 - 7231*Polynomial.X^16
      - 3160*Polynomial.X^17 + 24706*Polynomial.X^18 - 83622*Polynomial.X^19 + 223002*Polynomial.X^20
      - 525927*Polynomial.X^21 + 982232*Polynomial.X^22 - 1619843*Polynomial.X^23 + 2423257*Polynomial.X^24
      - 3089448*Polynomial.X^25 + 3694494*Polynomial.X^26 - 4251852*Polynomial.X^27 + 4528494*Polynomial.X^28
      - 4363524*Polynomial.X^29 + 3698244*Polynomial.X^30 - 2587464*Polynomial.X^31 + 1185921*Polynomial.X^32
    refine ⟨W, ?_⟩
    intro q
    have e0 : e137 2 0 = 2 := by decide
    have e1 : e137 2 1 = 0 := by decide
    have e2 : e137 2 2 = 0 := by decide
    have e3 : e137 2 3 = 2 := by decide
    have e4 : e137 2 4 = 6 := by decide
    simp only [H137, Finset.sum_range_succ, Finset.sum_range_zero,
      e0, e1, e2, e3, e4, P, W]
    norm_num [Finset.prod_range_succ, Finset.prod_Icc_succ_top]
    ring_nf
  have hmain := normalized_root_expansion 2 10 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) P hP0 hdiv
  have hfun : (fun q : ℝ => x137 q 2 - P.eval q) =
      (fun q : ℝ => -q ^ 4 * ch13KInfRoot q 2 -
        ((1 : ℝ) * q ^ 0 + (-1 : ℝ) * q ^ 2 + (1 : ℝ) * q ^ 3 + (-2 : ℝ) * q ^ 4 +
          (4 : ℝ) * q ^ 5 + (-7 : ℝ) * q ^ 6 + (11 : ℝ) * q ^ 7 + (-18 : ℝ) * q ^ 8 + (33 : ℝ) * q ^ 9)) := by
    funext q
    simp [x137, P]
    ring
  rw [← hfun]
  exact hmain

