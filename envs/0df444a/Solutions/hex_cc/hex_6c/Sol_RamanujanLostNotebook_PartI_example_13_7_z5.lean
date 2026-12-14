-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.example_13_7_z5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T03:38:38.599245+00:00
-- url     : https://prove2.me/submissions/b97b9a9a-46bc-4e0e-ac32-dfaa564ca459

import Definitions.hex_00.hex_fd.Def_RNotes_P2M_PartI_example_13_7_z2_aux
import Definitions.hex_96.hex_52.Def_RamanujanLostNotebook_PartI_ch13_ch13KInf
import Definitions.hex_4e.hex_37.Def_RamanujanLostNotebook_PartI_ch13_ch13KInfRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.example_13_7_z5`

Title: Normalized small-zero expansion 5.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Section 13.7, p. 297, unnumbered small-zero display 5.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

noncomputable section

private def P137_5 : Polynomial ℝ := 1 -Polynomial.X^5 + Polynomial.X^6 -2*Polynomial.X^7 + 4*Polynomial.X^8 -7*Polynomial.X^9 + 11*Polynomial.X^10 -17*Polynomial.X^11 + 27*Polynomial.X^12 -42*Polynomial.X^13 + 62*Polynomial.X^14 -90*Polynomial.X^15 + 132*Polynomial.X^16 -192*Polynomial.X^17 + 275*Polynomial.X^18 -398*Polynomial.X^19 + 591*Polynomial.X^20 -900*Polynomial.X^21 + 1417*Polynomial.X^22 -2327*Polynomial.X^23 + 3971*Polynomial.X^24
private def L137_5_0 : Polynomial ℝ := (1 - Polynomial.X) * (1 - Polynomial.X^2) * (1 - Polynomial.X^3) * (1 - Polynomial.X^4) * (1 - Polynomial.X^5) * (1 - Polynomial.X^6) * (1 - Polynomial.X^7) * (1 - Polynomial.X^8) * (1 - Polynomial.X^9)
private def L137_5_1 : Polynomial ℝ := (1 - Polynomial.X^2) * (1 - Polynomial.X^3) * (1 - Polynomial.X^4) * (1 - Polynomial.X^5) * (1 - Polynomial.X^6) * (1 - Polynomial.X^7) * (1 - Polynomial.X^8) * (1 - Polynomial.X^9)
private def L137_5_2 : Polynomial ℝ := (1 - Polynomial.X^3) * (1 - Polynomial.X^4) * (1 - Polynomial.X^5) * (1 - Polynomial.X^6) * (1 - Polynomial.X^7) * (1 - Polynomial.X^8) * (1 - Polynomial.X^9)
private def L137_5_3 : Polynomial ℝ := (1 - Polynomial.X^4) * (1 - Polynomial.X^5) * (1 - Polynomial.X^6) * (1 - Polynomial.X^7) * (1 - Polynomial.X^8) * (1 - Polynomial.X^9)
private def L137_5_4 : Polynomial ℝ := (1 - Polynomial.X^5) * (1 - Polynomial.X^6) * (1 - Polynomial.X^7) * (1 - Polynomial.X^8) * (1 - Polynomial.X^9)
private def L137_5_5 : Polynomial ℝ := (1 - Polynomial.X^6) * (1 - Polynomial.X^7) * (1 - Polynomial.X^8) * (1 - Polynomial.X^9)
private def L137_5_6 : Polynomial ℝ := (1 - Polynomial.X^7) * (1 - Polynomial.X^8) * (1 - Polynomial.X^9)
private def L137_5_7 : Polynomial ℝ := (1 - Polynomial.X^8) * (1 - Polynomial.X^9)
private def L137_5_8 : Polynomial ℝ := (1 - Polynomial.X^9)
private def L137_5_9 : Polynomial ℝ := 1
private def r137_5_0 : Polynomial ℝ := 0
private def r137_5_1 : Polynomial ℝ := Polynomial.X^20 -Polynomial.X^21 -Polynomial.X^22
private def r137_5_2 : Polynomial ℝ := Polynomial.X^12 -Polynomial.X^14 -Polynomial.X^15 -Polynomial.X^16 + Polynomial.X^17 -Polynomial.X^18 + 2*Polynomial.X^19 -4*Polynomial.X^20 + 7*Polynomial.X^21 -4*Polynomial.X^22 + 12*Polynomial.X^23 -14*Polynomial.X^24
private def r137_5_3 : Polynomial ℝ := Polynomial.X^6 -Polynomial.X^9 -Polynomial.X^10 -3*Polynomial.X^12 + 2*Polynomial.X^13 -4*Polynomial.X^14 + 9*Polynomial.X^15 -9*Polynomial.X^16 + 18*Polynomial.X^17 -22*Polynomial.X^18 + 34*Polynomial.X^19 -35*Polynomial.X^20 + 37*Polynomial.X^21 -38*Polynomial.X^22 + 2*Polynomial.X^23 + 57*Polynomial.X^24
private def r137_5_4 : Polynomial ℝ := Polynomial.X^2 -2*Polynomial.X^6 -2*Polynomial.X^8 + 2*Polynomial.X^9 -4*Polynomial.X^10 + 5*Polynomial.X^11 -5*Polynomial.X^12 + 11*Polynomial.X^13 -9*Polynomial.X^14 + 12*Polynomial.X^15 -8*Polynomial.X^16 -Polynomial.X^17 + 22*Polynomial.X^18 -61*Polynomial.X^19 + 111*Polynomial.X^20 -200*Polynomial.X^21 + 308*Polynomial.X^22 -406*Polynomial.X^23 + 429*Polynomial.X^24
private def r137_5_5 : Polynomial ℝ := 1 -Polynomial.X^2 -2*Polynomial.X^8 + 2*Polynomial.X^9 -3*Polynomial.X^10 + 6*Polynomial.X^11 -10*Polynomial.X^12 + 14*Polynomial.X^13 -20*Polynomial.X^14 + 29*Polynomial.X^15 -40*Polynomial.X^16 + 60*Polynomial.X^17 -82*Polynomial.X^18 + 111*Polynomial.X^19 -149*Polynomial.X^20 + 210*Polynomial.X^21 -299*Polynomial.X^22 + 438*Polynomial.X^23 -698*Polynomial.X^24
private def r137_5_6 : Polynomial ℝ := Polynomial.X^2 -Polynomial.X^6 -Polynomial.X^9 -Polynomial.X^10 + 2*Polynomial.X^13 -3*Polynomial.X^14 + 8*Polynomial.X^15 -11*Polynomial.X^16 + 16*Polynomial.X^17 -24*Polynomial.X^18 + 38*Polynomial.X^19 -55*Polynomial.X^20 + 74*Polynomial.X^21 -107*Polynomial.X^22 + 152*Polynomial.X^23 -212*Polynomial.X^24
private def r137_5_7 : Polynomial ℝ := Polynomial.X^6 -Polynomial.X^12 -Polynomial.X^14 -Polynomial.X^15 + Polynomial.X^17 -Polynomial.X^18 + 2*Polynomial.X^19 -3*Polynomial.X^20 + 8*Polynomial.X^21 -11*Polynomial.X^22 + 18*Polynomial.X^23 -27*Polynomial.X^24
private def r137_5_8 : Polynomial ℝ := Polynomial.X^12 -Polynomial.X^20 -Polynomial.X^21
private def r137_5_9 : Polynomial ℝ := Polynomial.X^20
private def R137_5_9 : Polynomial ℝ := Polynomial.X^20 * L137_5_9
private def R137_5_8 : Polynomial ℝ := Polynomial.X^12 * L137_5_8 - P137_5 * R137_5_9
private def R137_5_7 : Polynomial ℝ := Polynomial.X^6 * L137_5_7 - P137_5 * R137_5_8
private def R137_5_6 : Polynomial ℝ := Polynomial.X^2 * L137_5_6 - P137_5 * R137_5_7
private def R137_5_5 : Polynomial ℝ := Polynomial.X^0 * L137_5_5 - P137_5 * R137_5_6
private def R137_5_4 : Polynomial ℝ := Polynomial.X^0 * L137_5_4 - P137_5 * R137_5_5
private def R137_5_3 : Polynomial ℝ := Polynomial.X^2 * L137_5_3 - P137_5 * R137_5_4
private def R137_5_2 : Polynomial ℝ := Polynomial.X^6 * L137_5_2 - P137_5 * R137_5_3
private def R137_5_1 : Polynomial ℝ := Polynomial.X^12 * L137_5_1 - P137_5 * R137_5_2
private def R137_5_0 : Polynomial ℝ := Polynomial.X^20 * L137_5_0 - P137_5 * R137_5_1
private def w137_5_0 : Polynomial ℝ := 2 -2*Polynomial.X + 3*Polynomial.X^2 -5*Polynomial.X^3 + 9*Polynomial.X^4 -13*Polynomial.X^5 + 21*Polynomial.X^6 -35*Polynomial.X^7 + 51*Polynomial.X^8 -78*Polynomial.X^9 + 109*Polynomial.X^10 -160*Polynomial.X^11 + 235*Polynomial.X^12 -334*Polynomial.X^13 + 482*Polynomial.X^14 -712*Polynomial.X^15 + 1094*Polynomial.X^16 -1725*Polynomial.X^17 + 2843*Polynomial.X^18 -4882*Polynomial.X^19 + 1642*Polynomial.X^20 +
    3970*Polynomial.X^21 -Polynomial.X^22 -Polynomial.X^23 + Polynomial.X^25 + Polynomial.X^26 + Polynomial.X^27 + 2*Polynomial.X^28 -Polynomial.X^30 -Polynomial.X^33 -Polynomial.X^35 + Polynomial.X^38 + Polynomial.X^39 -Polynomial.X^40
private def w137_5_1 : Polynomial ℝ := 16 -17*Polynomial.X + 10*Polynomial.X^2 -36*Polynomial.X^4 + 78*Polynomial.X^5 -159*Polynomial.X^6 + 273*Polynomial.X^7 -413*Polynomial.X^8 + 567*Polynomial.X^9 -632*Polynomial.X^10 + 484*Polynomial.X^11 -6733*Polynomial.X^12 + 10267*Polynomial.X^13 -8986*Polynomial.X^14 + 19914*Polynomial.X^15 -24452*Polynomial.X^16 + 31581*Polynomial.X^17 -43434*Polynomial.X^18 + 56915*Polynomial.X^19 -66707*Polynomial.X^20 +
    63648*Polynomial.X^21 -80229*Polynomial.X^22 + 55595*Polynomial.X^23 + Polynomial.X^24 -Polynomial.X^27 -Polynomial.X^28 -Polynomial.X^29 + Polynomial.X^31
private def w137_5_2 : Polynomial ℝ := -158 + 331*Polynomial.X -608*Polynomial.X^2 + 947*Polynomial.X^3 -1261*Polynomial.X^4 + 1500*Polynomial.X^5 -8110*Polynomial.X^6 + 11868*Polynomial.X^7 -17234*Polynomial.X^8 + 32020*Polynomial.X^9 -42105*Polynomial.X^10 + 64245*Polynomial.X^11 -79604*Polynomial.X^12 + 110703*Polynomial.X^13 -148618*Polynomial.X^14 + 178120*Polynomial.X^15 -228947*Polynomial.X^16 + 256955*Polynomial.X^17 -281583*Polynomial.X^18 +
    247044*Polynomial.X^19 -186886*Polynomial.X^20 + 74783*Polynomial.X^21 + 124697*Polynomial.X^22 -226348*Polynomial.X^23
private def w137_5_3 : Polynomial ℝ := -415 -97*Polynomial.X -5403*Polynomial.X^2 + 7559*Polynomial.X^3 -10803*Polynomial.X^4 + 16416*Polynomial.X^5 -11731*Polynomial.X^6 + 17573*Polynomial.X^7 -15094*Polynomial.X^8 + 12993*Polynomial.X^9 + 678*Polynomial.X^10 -24811*Polynomial.X^11 + 55915*Polynomial.X^12 -135900*Polynomial.X^13 + 241516*Polynomial.X^14 -421114*Polynomial.X^15 + 676305*Polynomial.X^16 -1028187*Polynomial.X^17 + 1471816*Polynomial.X^18
    -1961556*Polynomial.X^19 + 2472318*Polynomial.X^20 -2775723*Polynomial.X^21 + 2610509*Polynomial.X^22 -1703559*Polynomial.X^23
private def w137_5_4 : Polynomial ℝ := -6018 + 9852*Polynomial.X -9269*Polynomial.X^2 + 14526*Polynomial.X^3 -22723*Polynomial.X^4 + 34464*Polynomial.X^5 -53077*Polynomial.X^6 + 81963*Polynomial.X^7 -113211*Polynomial.X^8 + 160596*Polynomial.X^9 -227570*Polynomial.X^10 + 312458*Polynomial.X^11 -417558*Polynomial.X^12 + 553682*Polynomial.X^13 -727756*Polynomial.X^14 + 944650*Polynomial.X^15 -1218039*Polynomial.X^16 + 1527035*Polynomial.X^17 -1890836*Polynomial.X^18 +
    2310750*Polynomial.X^19 -2778529*Polynomial.X^20 + 3195621*Polynomial.X^21 -3363544*Polynomial.X^22 + 2771758*Polynomial.X^23
private def w137_5_5 : Polynomial ℝ := 1496 -2605*Polynomial.X -2257*Polynomial.X^2 + 3722*Polynomial.X^3 -6143*Polynomial.X^4 + 9878*Polynomial.X^5 -9211*Polynomial.X^6 + 14055*Polynomial.X^7 -20955*Polynomial.X^8 + 37736*Polynomial.X^9 -50404*Polynomial.X^10 + 75532*Polynomial.X^11 -113903*Polynomial.X^12 + 160105*Polynomial.X^13 -226023*Polynomial.X^14 + 297671*Polynomial.X^15 -391554*Polynomial.X^16 + 510298*Polynomial.X^17 -654249*Polynomial.X^18 +
    804314*Polynomial.X^19 -949027*Polynomial.X^20 + 1079005*Polynomial.X^21 -1096916*Polynomial.X^22 + 841852*Polynomial.X^23
private def w137_5_6 : Polynomial ℝ := 339 -494*Polynomial.X + 744*Polynomial.X^2 -1166*Polynomial.X^3 + 1921*Polynomial.X^4 -3355*Polynomial.X^5 -958*Polynomial.X^6 + 1482*Polynomial.X^7 -2285*Polynomial.X^8 + 3536*Polynomial.X^9 -5540*Polynomial.X^10 + 8828*Polynomial.X^11 -7321*Polynomial.X^12 + 11038*Polynomial.X^13 -9840*Polynomial.X^14 + 20546*Polynomial.X^15 -31072*Polynomial.X^16 + 41166*Polynomial.X^17 -57543*Polynomial.X^18 + 78273*Polynomial.X^19
    -107171*Polynomial.X^20 + 123826*Polynomial.X^21 -134307*Polynomial.X^22 + 107217*Polynomial.X^23
private def w137_5_7 : Polynomial ℝ := 41 -62*Polynomial.X + 89*Polynomial.X^2 -130*Polynomial.X^3 + 189*Polynomial.X^4 -271*Polynomial.X^5 + 392*Polynomial.X^6 -581*Polynomial.X^7 + 885*Polynomial.X^8 -1397*Polynomial.X^9 + 2299*Polynomial.X^10 -3929*Polynomial.X^11 -60*Polynomial.X^12 + 83*Polynomial.X^13 -123*Polynomial.X^14 + 193*Polynomial.X^15 -309*Polynomial.X^16 + 517*Polynomial.X^17 -910*Polynomial.X^18 + 1644*Polynomial.X^19 + 3971*Polynomial.X^20
private def w137_5_8 : Polynomial ℝ := 1 -Polynomial.X + 2*Polynomial.X^2 -4*Polynomial.X^3 + 7*Polynomial.X^4 -11*Polynomial.X^5 + 17*Polynomial.X^6 -27*Polynomial.X^7 + 42*Polynomial.X^8 -62*Polynomial.X^9 + 90*Polynomial.X^10 -132*Polynomial.X^11 + 192*Polynomial.X^12 -275*Polynomial.X^13 + 398*Polynomial.X^14 -591*Polynomial.X^15 + 900*Polynomial.X^16 -1417*Polynomial.X^17 + 2327*Polynomial.X^18 -3971*Polynomial.X^19
private def w137_5_9 : Polynomial ℝ := 0

private lemma h137_5_9 : Polynomial.X^25 ∣ R137_5_9 - r137_5_9 := by
  simp only [R137_5_9, r137_5_9, L137_5_9, mul_one, sub_self]
  exact dvd_zero _
private lemma h137_5_8 : Polynomial.X^25 ∣ R137_5_8 - r137_5_8 := by
  have hw : Polynomial.X^25 ∣ (Polynomial.X^12 * L137_5_8 - P137_5 * r137_5_9 - r137_5_8) := by
    refine ⟨w137_5_8, ?_⟩
    simp only [w137_5_8, r137_5_9, r137_5_8, L137_5_8, P137_5]
    ring
  have hdecomp : R137_5_8 - r137_5_8 = -P137_5 * (R137_5_9 - r137_5_9) + (Polynomial.X^12 * L137_5_8 - P137_5 * r137_5_9 - r137_5_8) := by
    simp only [R137_5_8]; ring
  rw [hdecomp]
  exact dvd_add (dvd_mul_of_dvd_right h137_5_9 _) hw
private lemma h137_5_7 : Polynomial.X^25 ∣ R137_5_7 - r137_5_7 := by
  have hw : Polynomial.X^25 ∣ (Polynomial.X^6 * L137_5_7 - P137_5 * r137_5_8 - r137_5_7) := by
    refine ⟨w137_5_7, ?_⟩
    simp only [w137_5_7, r137_5_8, r137_5_7, L137_5_7, P137_5]
    ring
  have hdecomp : R137_5_7 - r137_5_7 = -P137_5 * (R137_5_8 - r137_5_8) + (Polynomial.X^6 * L137_5_7 - P137_5 * r137_5_8 - r137_5_7) := by
    simp only [R137_5_7]; ring
  rw [hdecomp]
  exact dvd_add (dvd_mul_of_dvd_right h137_5_8 _) hw
private lemma h137_5_6 : Polynomial.X^25 ∣ R137_5_6 - r137_5_6 := by
  have hw : Polynomial.X^25 ∣ (Polynomial.X^2 * L137_5_6 - P137_5 * r137_5_7 - r137_5_6) := by
    refine ⟨w137_5_6, ?_⟩
    simp only [w137_5_6, r137_5_7, r137_5_6, L137_5_6, P137_5]
    ring
  have hdecomp : R137_5_6 - r137_5_6 = -P137_5 * (R137_5_7 - r137_5_7) + (Polynomial.X^2 * L137_5_6 - P137_5 * r137_5_7 - r137_5_6) := by
    simp only [R137_5_6]; ring
  rw [hdecomp]
  exact dvd_add (dvd_mul_of_dvd_right h137_5_7 _) hw
private lemma h137_5_5 : Polynomial.X^25 ∣ R137_5_5 - r137_5_5 := by
  have hw : Polynomial.X^25 ∣ (Polynomial.X^0 * L137_5_5 - P137_5 * r137_5_6 - r137_5_5) := by
    refine ⟨w137_5_5, ?_⟩
    simp only [w137_5_5, r137_5_6, r137_5_5, L137_5_5, P137_5]
    ring
  have hdecomp : R137_5_5 - r137_5_5 = -P137_5 * (R137_5_6 - r137_5_6) + (Polynomial.X^0 * L137_5_5 - P137_5 * r137_5_6 - r137_5_5) := by
    simp only [R137_5_5]; ring
  rw [hdecomp]
  exact dvd_add (dvd_mul_of_dvd_right h137_5_6 _) hw
private lemma h137_5_4 : Polynomial.X^25 ∣ R137_5_4 - r137_5_4 := by
  have hw : Polynomial.X^25 ∣ (Polynomial.X^0 * L137_5_4 - P137_5 * r137_5_5 - r137_5_4) := by
    refine ⟨w137_5_4, ?_⟩
    simp only [w137_5_4, r137_5_5, r137_5_4, L137_5_4, P137_5]
    ring
  have hdecomp : R137_5_4 - r137_5_4 = -P137_5 * (R137_5_5 - r137_5_5) + (Polynomial.X^0 * L137_5_4 - P137_5 * r137_5_5 - r137_5_4) := by
    simp only [R137_5_4]; ring
  rw [hdecomp]
  exact dvd_add (dvd_mul_of_dvd_right h137_5_5 _) hw
private lemma h137_5_3 : Polynomial.X^25 ∣ R137_5_3 - r137_5_3 := by
  have hw : Polynomial.X^25 ∣ (Polynomial.X^2 * L137_5_3 - P137_5 * r137_5_4 - r137_5_3) := by
    refine ⟨w137_5_3, ?_⟩
    simp only [w137_5_3, r137_5_4, r137_5_3, L137_5_3, P137_5]
    ring
  have hdecomp : R137_5_3 - r137_5_3 = -P137_5 * (R137_5_4 - r137_5_4) + (Polynomial.X^2 * L137_5_3 - P137_5 * r137_5_4 - r137_5_3) := by
    simp only [R137_5_3]; ring
  rw [hdecomp]
  exact dvd_add (dvd_mul_of_dvd_right h137_5_4 _) hw
private lemma h137_5_2 : Polynomial.X^25 ∣ R137_5_2 - r137_5_2 := by
  have hw : Polynomial.X^25 ∣ (Polynomial.X^6 * L137_5_2 - P137_5 * r137_5_3 - r137_5_2) := by
    refine ⟨w137_5_2, ?_⟩
    simp only [w137_5_2, r137_5_3, r137_5_2, L137_5_2, P137_5]
    ring
  have hdecomp : R137_5_2 - r137_5_2 = -P137_5 * (R137_5_3 - r137_5_3) + (Polynomial.X^6 * L137_5_2 - P137_5 * r137_5_3 - r137_5_2) := by
    simp only [R137_5_2]; ring
  rw [hdecomp]
  exact dvd_add (dvd_mul_of_dvd_right h137_5_3 _) hw
private lemma h137_5_1 : Polynomial.X^25 ∣ R137_5_1 - r137_5_1 := by
  have hw : Polynomial.X^25 ∣ (Polynomial.X^12 * L137_5_1 - P137_5 * r137_5_2 - r137_5_1) := by
    refine ⟨w137_5_1, ?_⟩
    simp only [w137_5_1, r137_5_2, r137_5_1, L137_5_1, P137_5]
    ring
  have hdecomp : R137_5_1 - r137_5_1 = -P137_5 * (R137_5_2 - r137_5_2) + (Polynomial.X^12 * L137_5_1 - P137_5 * r137_5_2 - r137_5_1) := by
    simp only [R137_5_1]; ring
  rw [hdecomp]
  exact dvd_add (dvd_mul_of_dvd_right h137_5_2 _) hw
private lemma h137_5_0 : Polynomial.X^25 ∣ R137_5_0 - r137_5_0 := by
  have hw : Polynomial.X^25 ∣ (Polynomial.X^20 * L137_5_0 - P137_5 * r137_5_1 - r137_5_0) := by
    refine ⟨w137_5_0, ?_⟩
    simp only [w137_5_0, r137_5_1, r137_5_0, L137_5_0, P137_5]
    ring
  have hdecomp : R137_5_0 - r137_5_0 = -P137_5 * (R137_5_1 - r137_5_1) + (Polynomial.X^20 * L137_5_0 - P137_5 * r137_5_1 - r137_5_0) := by
    simp only [R137_5_0]; ring
  rw [hdecomp]
  exact dvd_add (dvd_mul_of_dvd_right h137_5_1 _) hw

private lemma h137_5_eval : ∀ q : ℝ, H137 q 5 10 (P137_5.eval q) = R137_5_0.eval q := by
  intro q
  have e0 : e137 5 0 = 20 := by decide
  have e1 : e137 5 1 = 12 := by decide
  have e2 : e137 5 2 = 6 := by decide
  have e3 : e137 5 3 = 2 := by decide
  have e4 : e137 5 4 = 0 := by decide
  have e5 : e137 5 5 = 0 := by decide
  have e6 : e137 5 6 = 2 := by decide
  have e7 : e137 5 7 = 6 := by decide
  have e8 : e137 5 8 = 12 := by decide
  have e9 : e137 5 9 = 20 := by decide
  simp only [H137, Finset.sum_range_succ, Finset.sum_range_zero,
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, P137_5, R137_5_0, R137_5_1, R137_5_2, R137_5_3, R137_5_4, R137_5_5, R137_5_6, R137_5_7, R137_5_8, R137_5_9,
    L137_5_0, L137_5_1, L137_5_2, L137_5_3, L137_5_4, L137_5_5, L137_5_6, L137_5_7, L137_5_8, L137_5_9]
  norm_num [Finset.prod_range_succ, Finset.prod_Icc_succ_top]
  ring

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun q : ℝ => -q ^ 10 * ch13KInfRoot q 5 - ((1 : ℝ) * q ^ 0 + (-1 : ℝ) * q ^ 5 + (1 : ℝ) * q ^ 6 + (-2 : ℝ) * q ^ 7 + (4 : ℝ) * q ^ 8 + (-7 : ℝ) * q ^ 9 + (11 : ℝ) * q ^ 10 + (-17 : ℝ) * q ^ 11 + (27 : ℝ) * q ^ 12 + (-42 : ℝ) * q ^ 13 + (62 : ℝ) * q ^ 14 + (-90 : ℝ) * q ^ 15 + (132 : ℝ) * q ^ 16 + (-192 : ℝ) * q ^ 17 + (275 : ℝ) * q ^ 18 + (-398 : ℝ) * q ^ 19 + (591 : ℝ) * q ^ 20 + (-900 : ℝ) * q ^ 21 + (1417 : ℝ) * q ^ 22
          + (-2327 : ℝ) * q ^ 23 + (3971 : ℝ) * q ^ 24))
      (fun q : ℝ => q ^ 25) := by
  have hP0 : P137_5.eval 0 = 1 := by simp [P137_5]
  have hdiv : ∃ W : Polynomial ℝ, ∀ q, H137 q 5 10 (P137_5.eval q) = q^25 * W.eval q := by
    have h0' : Polynomial.X^25 ∣ R137_5_0 := by
      simpa [r137_5_0] using h137_5_0
    obtain ⟨W, hW⟩ := h0'
    refine ⟨W, ?_⟩
    intro q
    rw [h137_5_eval q, hW, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have hmain : Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun q : ℝ => x137 q 5 - P137_5.eval q)
      (fun q : ℝ => q ^ 25) := by
    exact normalized_root_expansion 5 25 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) P137_5 hP0 hdiv
  have hfun : (fun q : ℝ => x137 q 5 - P137_5.eval q) =
      (fun q : ℝ => -q ^ 10 * ch13KInfRoot q 5 -
        ((1 : ℝ) * q ^ 0 + (-1 : ℝ) * q ^ 5 + (1 : ℝ) * q ^ 6 + (-2 : ℝ) * q ^ 7 + (4 : ℝ) * q ^ 8 + (-7 : ℝ) * q ^ 9 + (11 : ℝ) * q ^ 10 + (-17 : ℝ) * q ^ 11 + (27 : ℝ) * q ^ 12 + (-42 : ℝ) * q ^ 13 + (62 : ℝ) * q ^ 14 + (-90 : ℝ) * q ^ 15 + (132 : ℝ) * q ^ 16 + (-192 : ℝ) * q ^ 17 + (275 : ℝ) * q ^ 18 + (-398 : ℝ) * q ^ 19 + (591 : ℝ) * q ^ 20 + (-900 : ℝ) * q ^ 21 + (1417 : ℝ) * q ^ 22 + (-2327 : ℝ) * q ^ 23 + (3971 : ℝ) *
            q ^ 24)) := by
    funext q
    simp only [x137, P137_5, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    ring
  rw [← hfun]
  exact hmain
