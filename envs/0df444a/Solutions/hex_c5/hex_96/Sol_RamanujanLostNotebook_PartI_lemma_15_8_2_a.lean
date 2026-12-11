-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_15_8_2_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T20:11:04.958339+00:00
-- url     : https://prove2.me/submissions/ef36c1e4-4e6b-45c7-b7e9-3791594ad832

import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_04.hex_d9.Def_RamanujanLostNotebook_PartI_ch15_ch15P14
import Definitions.hex_cc.hex_70.Def_RamanujanLostNotebook_PartI_ch15_ch15R14
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib
import Definitions.hex_d7.hex_7a.Def_RNotes_P2M_PartI_lemma_15_8_2_a_aux

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_15_8_2_a`

Title: First order-fourteen rational quotient identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Lemma 15.8.2, p. 357, eq. (15.8.5).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ch15P14 q + 49 / ch15P14 q = ch15R14 q - 1 + 48 / ch15R14 q + 64 / ch15R14 q ^ 2 := by
  have hqabs : |q| < 1 := by simpa [abs_of_pos hq0] using hq1
  have hEulerF (x : ℂ) : eulerF x =
      RNotes.PartIII.Chapter06.Entry_6_4_3_Period.eulerDisk643 x := by
    unfold eulerF qPochInf RNotes.PartIII.Chapter06.Entry_6_4_3_Period.eulerDisk643
    apply tprod_congr
    intro n
    rw [pow_succ]
    ring
  have hF (d : ℕ) (hd : d ≠ 0) :
      ch15F (q^d) = RNotes.P2M.PartI.Lemma1582AAux.E (q^d) := by
    unfold ch15F RNotes.P2M.PartI.Lemma1582AAux.E
    rw [hEulerF]
    have h := RNotes.P2M.PartI.Lemma1582AAux.eulerDisk_eq_E (q^d) (by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg q) hqabs hd)
    simpa using congrArg Complex.re h
  have hmain := RNotes.P2M.PartI.Lemma1582AAux.degree4_euler q hq0 hq1
  have hqne : q ≠ 0 := hq0.ne'
  have hE1ne : RNotes.P2M.PartI.Lemma1582AAux.E q ≠ 0 := by
    simpa using RNotes.PartI.Chapter02.Euler251Products.E_ne q hq0 hq1 1 (by decide)
  have hE2ne : RNotes.P2M.PartI.Lemma1582AAux.E (q^2) ≠ 0 :=
    RNotes.PartI.Chapter02.Euler251Products.E_ne q hq0 hq1 2 (by decide)
  have hE7ne : RNotes.P2M.PartI.Lemma1582AAux.E (q^7) ≠ 0 :=
    RNotes.PartI.Chapter02.Euler251Products.E_ne q hq0 hq1 7 (by decide)
  have hE14ne : RNotes.P2M.PartI.Lemma1582AAux.E (q^14) ≠ 0 :=
    RNotes.PartI.Chapter02.Euler251Products.E_ne q hq0 hq1 14 (by decide)
  have hF0 : ch15F q = RNotes.P2M.PartI.Lemma1582AAux.E q := by
    simpa using hF 1 (by decide)
  unfold ch15P14 ch15R14
  rw [hF0, hF 2 (by decide), hF 7 (by decide), hF 14 (by decide)]
  set a := RNotes.P2M.PartI.Lemma1582AAux.E q with ha_def
  set b := RNotes.P2M.PartI.Lemma1582AAux.E (q^2) with hb_def
  set c := RNotes.P2M.PartI.Lemma1582AAux.E (q^7) with hc_def
  set d := RNotes.P2M.PartI.Lemma1582AAux.E (q^14) with hd_def
  have ha : a ≠ 0 := by rw [ha_def]; exact hE1ne
  have hb : b ≠ 0 := by rw [hb_def]; exact hE2ne
  have hc : c ≠ 0 := by rw [hc_def]; exact hE7ne
  have hd : d ≠ 0 := by rw [hd_def]; exact hE14ne
  have hmain' : q^1*a^10*b^6*c^2*d^6 + 49*q^3*a^2*b^6*c^10*d^6 -
      q^1*a^9*b^3*c^9*d^3 + q^2*a^6*b^6*c^6*d^6 -
      48*q^3*a^3*b^9*c^3*d^9 - 64*q^4*b^12*d^12 = 0 := by
    simpa using hmain
  have hprod : q^2 * (a*b*c*d)^6 *
      ((a/c)^4/q + 49/((a/c)^4/q) - ((a*c)/(b*d))^3/q + 1
        - 48/(((a*c)/(b*d))^3/q) - 64/(((a*c)/(b*d))^3/q)^2) = 0 := by
    field_simp [hqne, ha, hb, hc, hd]
    linear_combination hmain'
  have hfac : q^2 * (a*b*c*d)^6 ≠ 0 := by positivity
  have hG := (mul_eq_zero.mp hprod).resolve_left hfac
  linear_combination hG
