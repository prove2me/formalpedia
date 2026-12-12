-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_3_4_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-12T00:25:00.543427+00:00
-- url     : https://prove2.me/submissions/37bc8f43-1b45-41e9-9fb3-6060f3c60596

import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_5f.hex_18.Def_RamanujanLostNotebook_PartI_ch03_ch03Cubic
import Definitions.hex_70.hex_7f.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicConverges
import Definitions.hex_aa.hex_c2.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicReal
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_cd.hex_87.Def_RamanujanLostNotebook_PartI_ch03_ch03SignedRoot
import Definitions.hex_73.hex_4c.Def_RNotes_P2M_PartI_cubic_cf_theta_r3
import Theorems.hex_90.hex_a8.Thm_RamanujanLostNotebook_PartI_entry_3_3_1_a
import Definitions.hex_a3.hex_f3.Def_RNotes_P2M_PartI_cubic_cf_H_r2
import Definitions.hex_ff.hex_b6.Def_RNotes_P2M_PartI_theorem_3_4_2_aux
import Definitions.hex_fa.hex_be.Def_RNotes_PartI_Chapter05_ThetaConstants
import Definitions.hex_f5.hex_f2.Def_RNotes_PartI_Chapter02_Euler251Products
import Definitions.hex_cb.hex_ff.Def_RNotes_PartI_Chapter02_QPochRLemmas
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_3_4_2`

Title: Cubic value at negative exp of minus pi sqrt five.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Theorem 3.4.2, p. 101, eq. (3.4.6).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes
open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter05.ThetaConstants

noncomputable section

private abbrev EE (x : ℝ) : ℝ := RNotes.PartI.Chapter02.qPochR x x

private lemma phiR_eq_thetaThree (x : ℝ) (hx : x ≠ 0) :
    phiR x = thetaThree x := by
  have h := phi_ofReal x
  have h2 : phiR x = (phi (x:ℂ)).re := by rw [h]; simp
  rw [h2, phi_eq_theta x (by exact_mod_cast hx)]
  rfl

private lemma realPoch_eq (a q : ℝ) (hq : |q| < 1) :
    realQPoch a q = qPochR a q := by
  have h := congrArg Complex.re (Euler251Products.poch_cast a q hq)
  simpa [realQPoch] using h.symm

private lemma qPochR_neg_mul (x : ℝ) (hx : |x| < 1) :
    qPochR (-x) (x^2) * qPochR x (x^2) = qPochR (x^2) (x^4) := by
  have hx2 : |x^2| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx (by norm_num)
  have h1 : Multipliable (fun k : ℕ => 1 + x * (x^2)^k) := by
    simpa only [neg_mul, sub_neg_eq_add] using qPochR_multipliable (-x) (x^2) hx2
  have h2 : Multipliable (fun k : ℕ => 1 - x * (x^2)^k) := qPochR_multipliable x (x^2) hx2
  simp only [qPochR]
  rw [show (∏' n : ℕ, (1 - (-x) * (x^2)^n)) = ∏' n : ℕ, (1 + x * (x^2)^n) by
        apply tprod_congr; intro n; ring]
  rw [← h1.tprod_mul h2]
  apply tprod_congr
  intro k
  ring

private lemma qPochR_neg_sq (x : ℝ) (hx : |x| < 1) :
    qPochR (-x) (x^2) = (qPochR (x^2) (x^2))^2 / (qPochR x x * qPochR (x^4) (x^4)) := by
  have hx2 : |x^2| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx (by norm_num)
  have hx4 : |x^4| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx (by norm_num)
  have hD : qPochR (x^2) (x^2) ≠ 0 := qPochR_ne_zero _ _ hx2 hx2
  have hE : qPochR x x ≠ 0 := qPochR_ne_zero _ _ hx hx
  have hF : qPochR (x^4) (x^4) ≠ 0 := qPochR_ne_zero _ _ hx4 hx4
  have hB : qPochR x (x^2) = qPochR x x / qPochR (x^2) (x^2) := by
    have heo := qPochR_self_even_odd x hx
    rw [heo]; field_simp [hD]
  have hC : qPochR (x^2) (x^4) = qPochR (x^2) (x^2) / qPochR (x^4) (x^4) := by
    have heo := qPochR_self_even_odd (x^2) hx2
    rw [show (x^2)^2 = x^4 by ring] at heo
    rw [heo]; field_simp [hF]
  have hp := qPochR_neg_mul x hx
  rw [hB, hC] at hp
  field_simp [hD, hE, hF] at hp ⊢
  linarith

private lemma phiR_eq_prod (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    phiR x = (EE (x^2))^5 / ((EE x)^2 * (EE (x^4))^2) := by
  have hx : |x| < 1 := by rw [abs_of_pos hx0]; exact hx1
  have hx2 : |x^2| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx (by norm_num)
  have hx4 : |x^4| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx (by norm_num)
  have ht := thetaThree_product x hx0 hx1
  rw [phiR_eq_thetaThree x (ne_of_gt hx0), ht,
    realPoch_eq (x^2) (x^2) hx2, realPoch_eq (-x) (x^2) hx2, qPochR_neg_sq x hx]
  unfold EE
  field_simp

private abbrev mF8 (q : ℝ) : ℝ := ((EE q)^8 * (EE (q^3))^8 * (EE (q^4))^8 * (EE (q^5))^8 * (EE (q^12))^8 * (EE (q^15))^8 * (EE (q^20))^8 * (EE (q^60))^8)
private abbrev mR0 (q : ℝ) : ℝ := (EE q)^2*(EE (q^2))^15*(EE (q^3))^2*(EE (q^4))^2*(EE (q^5))^6*(EE (q^6))^15*(EE (q^10))^5*(EE (q^12))^2*(EE (q^15))^6*(EE (q^20))^6*(EE (q^30))^5*(EE (q^60))^6
private abbrev mR1 (q : ℝ) : ℝ := (EE q)^6*(EE (q^2))^5*(EE (q^3))^6*(EE (q^4))^6*(EE (q^5))^2*(EE (q^6))^5*(EE (q^10))^15*(EE (q^12))^6*(EE (q^15))^2*(EE (q^20))^2*(EE (q^30))^15*(EE (q^60))^2
private abbrev mR2 (q : ℝ) : ℝ := (EE q)^8*(EE (q^4))^8*(EE (q^6))^20*(EE (q^10))^20*(EE (q^15))^8*(EE (q^60))^8
private abbrev mR3 (q : ℝ) : ℝ := (EE q)^6*(EE (q^2))^5*(EE (q^3))^2*(EE (q^4))^6*(EE (q^5))^2*(EE (q^6))^15*(EE (q^10))^15*(EE (q^12))^2*(EE (q^15))^6*(EE (q^20))^2*(EE (q^30))^5*(EE (q^60))^6
private abbrev mR4 (q : ℝ) : ℝ := (EE q)^2*(EE (q^2))^15*(EE (q^3))^6*(EE (q^4))^2*(EE (q^5))^6*(EE (q^6))^5*(EE (q^10))^5*(EE (q^12))^6*(EE (q^15))^2*(EE (q^20))^6*(EE (q^30))^15*(EE (q^60))^2
private abbrev mR5 (q : ℝ) : ℝ := (EE (q^2))^20*(EE (q^3))^8*(EE (q^5))^8*(EE (q^12))^8*(EE (q^20))^8*(EE (q^30))^20
private abbrev mM5expr (q : ℝ) : ℝ :=
  (phiR q)^3 * (phiR (q^3))^3 * phiR (q^5) * phiR (q^15)
  + 5 * (phiR q * phiR (q^3) * (phiR (q^5))^3 * (phiR (q^15))^3)
  - (phiR (q^3))^4 * (phiR (q^5))^4
  - 3 * (phiR q * (phiR (q^3))^3 * (phiR (q^5))^3 * phiR (q^15))
  - 3 * ((phiR q)^3 * phiR (q^3) * phiR (q^5) * (phiR (q^15))^3)
  + (phiR q)^4 * (phiR (q^15))^4

/-- Row identity rowid0 of M5c, cleared to a monomial identity. -/
private theorem rowid0 (q : ℝ)
    (hp1 : phiR q = (EE (q^2))^5 / ((EE q)^2 * (EE (q^4))^2))
    (hp3 : phiR (q^3) = (EE (q^6))^5 / ((EE (q^3))^2 * (EE (q^12))^2))
    (hp5 : phiR (q^5) = (EE (q^10))^5 / ((EE (q^5))^2 * (EE (q^20))^2))
    (hp15 : phiR (q^15) = (EE (q^30))^5 / ((EE (q^15))^2 * (EE (q^60))^2))
    (hE1 : EE q ≠ 0) (hE3 : EE (q^3) ≠ 0) (hE4 : EE (q^4) ≠ 0)
    (hE5 : EE (q^5) ≠ 0) (hE12 : EE (q^12) ≠ 0) (hE15 : EE (q^15) ≠ 0)
    (hE20 : EE (q^20) ≠ 0) (hE60 : EE (q^60) ≠ 0) :
    mR0 q = mF8 q * ((phiR q)^3 * (phiR (q^3))^3 * phiR (q^5) * phiR (q^15)) := by
  unfold mR0 mF8
  rw [hp1, hp3, hp5, hp15]
  field_simp [hE1, hE3, hE4, hE5, hE12, hE15, hE20, hE60]

/-- Row identity rowid1 of M5c, cleared to a monomial identity. -/
private theorem rowid1 (q : ℝ)
    (hp1 : phiR q = (EE (q^2))^5 / ((EE q)^2 * (EE (q^4))^2))
    (hp3 : phiR (q^3) = (EE (q^6))^5 / ((EE (q^3))^2 * (EE (q^12))^2))
    (hp5 : phiR (q^5) = (EE (q^10))^5 / ((EE (q^5))^2 * (EE (q^20))^2))
    (hp15 : phiR (q^15) = (EE (q^30))^5 / ((EE (q^15))^2 * (EE (q^60))^2))
    (hE1 : EE q ≠ 0) (hE3 : EE (q^3) ≠ 0) (hE4 : EE (q^4) ≠ 0)
    (hE5 : EE (q^5) ≠ 0) (hE12 : EE (q^12) ≠ 0) (hE15 : EE (q^15) ≠ 0)
    (hE20 : EE (q^20) ≠ 0) (hE60 : EE (q^60) ≠ 0) :
    mR1 q = mF8 q * (phiR q * phiR (q^3) * (phiR (q^5))^3 * (phiR (q^15))^3) := by
  unfold mR1 mF8
  rw [hp1, hp3, hp5, hp15]
  field_simp [hE1, hE3, hE4, hE5, hE12, hE15, hE20, hE60]

/-- Row identity rowid2 of M5c, cleared to a monomial identity. -/
private theorem rowid2 (q : ℝ)
    (hp1 : phiR q = (EE (q^2))^5 / ((EE q)^2 * (EE (q^4))^2))
    (hp3 : phiR (q^3) = (EE (q^6))^5 / ((EE (q^3))^2 * (EE (q^12))^2))
    (hp5 : phiR (q^5) = (EE (q^10))^5 / ((EE (q^5))^2 * (EE (q^20))^2))
    (hp15 : phiR (q^15) = (EE (q^30))^5 / ((EE (q^15))^2 * (EE (q^60))^2))
    (hE1 : EE q ≠ 0) (hE3 : EE (q^3) ≠ 0) (hE4 : EE (q^4) ≠ 0)
    (hE5 : EE (q^5) ≠ 0) (hE12 : EE (q^12) ≠ 0) (hE15 : EE (q^15) ≠ 0)
    (hE20 : EE (q^20) ≠ 0) (hE60 : EE (q^60) ≠ 0) :
    mR2 q = mF8 q * ((phiR (q^3))^4 * (phiR (q^5))^4) := by
  unfold mR2 mF8
  rw [hp3, hp5]
  field_simp [hE1, hE3, hE4, hE5, hE12, hE15, hE20, hE60]

/-- Row identity rowid3 of M5c, cleared to a monomial identity. -/
private theorem rowid3 (q : ℝ)
    (hp1 : phiR q = (EE (q^2))^5 / ((EE q)^2 * (EE (q^4))^2))
    (hp3 : phiR (q^3) = (EE (q^6))^5 / ((EE (q^3))^2 * (EE (q^12))^2))
    (hp5 : phiR (q^5) = (EE (q^10))^5 / ((EE (q^5))^2 * (EE (q^20))^2))
    (hp15 : phiR (q^15) = (EE (q^30))^5 / ((EE (q^15))^2 * (EE (q^60))^2))
    (hE1 : EE q ≠ 0) (hE3 : EE (q^3) ≠ 0) (hE4 : EE (q^4) ≠ 0)
    (hE5 : EE (q^5) ≠ 0) (hE12 : EE (q^12) ≠ 0) (hE15 : EE (q^15) ≠ 0)
    (hE20 : EE (q^20) ≠ 0) (hE60 : EE (q^60) ≠ 0) :
    mR3 q = mF8 q * (phiR q * (phiR (q^3))^3 * (phiR (q^5))^3 * phiR (q^15)) := by
  unfold mR3 mF8
  rw [hp1, hp3, hp5, hp15]
  field_simp [hE1, hE3, hE4, hE5, hE12, hE15, hE20, hE60]

/-- Row identity rowid4 of M5c, cleared to a monomial identity. -/
private theorem rowid4 (q : ℝ)
    (hp1 : phiR q = (EE (q^2))^5 / ((EE q)^2 * (EE (q^4))^2))
    (hp3 : phiR (q^3) = (EE (q^6))^5 / ((EE (q^3))^2 * (EE (q^12))^2))
    (hp5 : phiR (q^5) = (EE (q^10))^5 / ((EE (q^5))^2 * (EE (q^20))^2))
    (hp15 : phiR (q^15) = (EE (q^30))^5 / ((EE (q^15))^2 * (EE (q^60))^2))
    (hE1 : EE q ≠ 0) (hE3 : EE (q^3) ≠ 0) (hE4 : EE (q^4) ≠ 0)
    (hE5 : EE (q^5) ≠ 0) (hE12 : EE (q^12) ≠ 0) (hE15 : EE (q^15) ≠ 0)
    (hE20 : EE (q^20) ≠ 0) (hE60 : EE (q^60) ≠ 0) :
    mR4 q = mF8 q * ((phiR q)^3 * phiR (q^3) * phiR (q^5) * (phiR (q^15))^3) := by
  unfold mR4 mF8
  rw [hp1, hp3, hp5, hp15]
  field_simp [hE1, hE3, hE4, hE5, hE12, hE15, hE20, hE60]

/-- Row identity rowid5 of M5c, cleared to a monomial identity. -/
private theorem rowid5 (q : ℝ)
    (hp1 : phiR q = (EE (q^2))^5 / ((EE q)^2 * (EE (q^4))^2))
    (hp3 : phiR (q^3) = (EE (q^6))^5 / ((EE (q^3))^2 * (EE (q^12))^2))
    (hp5 : phiR (q^5) = (EE (q^10))^5 / ((EE (q^5))^2 * (EE (q^20))^2))
    (hp15 : phiR (q^15) = (EE (q^30))^5 / ((EE (q^15))^2 * (EE (q^60))^2))
    (hE1 : EE q ≠ 0) (hE3 : EE (q^3) ≠ 0) (hE4 : EE (q^4) ≠ 0)
    (hE5 : EE (q^5) ≠ 0) (hE12 : EE (q^12) ≠ 0) (hE15 : EE (q^15) ≠ 0)
    (hE20 : EE (q^20) ≠ 0) (hE60 : EE (q^60) ≠ 0) :
    mR5 q = mF8 q * ((phiR q)^4 * (phiR (q^15))^4) := by
  unfold mR5 mF8
  rw [hp1, hp15]
  field_simp [hE1, hE3, hE4, hE5, hE12, hE15, hE20, hE60]

/-- The sum of the six row identities. -/
private theorem rowid_sum (q : ℝ)
    (hr0 : mR0 q = mF8 q * ((phiR q)^3 * (phiR (q^3))^3 * phiR (q^5) * phiR (q^15)))
    (hr1 : mR1 q = mF8 q * (phiR q * phiR (q^3) * (phiR (q^5))^3 * (phiR (q^15))^3))
    (hr2 : mR2 q = mF8 q * ((phiR (q^3))^4 * (phiR (q^5))^4))
    (hr3 : mR3 q = mF8 q * (phiR q * (phiR (q^3))^3 * (phiR (q^5))^3 * phiR (q^15)))
    (hr4 : mR4 q = mF8 q * ((phiR q)^3 * phiR (q^3) * phiR (q^5) * (phiR (q^15))^3))
    (hr5 : mR5 q = mF8 q * ((phiR q)^4 * (phiR (q^15))^4)) :
    mR0 q + 5 * mR1 q - mR2 q - 3 * mR3 q - 3 * mR4 q + mR5 q
      = mF8 q * (((phiR q)^3 * (phiR (q^3))^3 * phiR (q^5) * phiR (q^15)) + 5 * (phiR q * phiR (q^3) * (phiR (q^5))^3 * (phiR (q^15))^3) - ((phiR (q^3))^4 * (phiR (q^5))^4) - 3 * (phiR q * (phiR (q^3))^3 * (phiR (q^5))^3 * phiR (q^15)) - 3 * ((phiR q)^3 * phiR (q^3) * phiR (q^5) * (phiR (q^15))^3) + ((phiR q)^4 * (phiR (q^15))^4)) := by
  rw [hr0, hr1, hr2, hr3, hr4, hr5]
  ring

/-- The multiplier identity M5c, in the theta variables
`a = φ(q)`, `b = φ(q³)`, `c = φ(q⁵)`, `d = φ(q¹⁵)`. -/
private theorem M5c (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : mM5expr q = 0 := by
  have hx : |q| < 1 := by rw [abs_of_pos h0]; exact h1
  have hpow (d : ℕ) (hd : d ≠ 0) : |q^d| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hx hd
  have hp1 : phiR q = (EE (q^2))^5 / ((EE q)^2 * (EE (q^4))^2) :=
    phiR_eq_prod q h0 h1
  have hp3 : phiR (q^3) = (EE (q^6))^5 / ((EE (q^3))^2 * (EE (q^12))^2) := by
    have h := phiR_eq_prod (q^3) (pow_pos h0 3) (pow_lt_one₀ h0.le h1 (by norm_num))
    rw [show (q^3)^2 = q^6 by ring, show (q^3)^4 = q^12 by ring] at h
    exact h
  have hp5 : phiR (q^5) = (EE (q^10))^5 / ((EE (q^5))^2 * (EE (q^20))^2) := by
    have h := phiR_eq_prod (q^5) (pow_pos h0 5) (pow_lt_one₀ h0.le h1 (by norm_num))
    rw [show (q^5)^2 = q^10 by ring, show (q^5)^4 = q^20 by ring] at h
    exact h
  have hp15 : phiR (q^15) = (EE (q^30))^5 / ((EE (q^15))^2 * (EE (q^60))^2) := by
    have h := phiR_eq_prod (q^15) (pow_pos h0 15) (pow_lt_one₀ h0.le h1 (by norm_num))
    rw [show (q^15)^2 = q^30 by ring, show (q^15)^4 = q^60 by ring] at h
    exact h
  have hE1 : EE q ≠ 0 := qPochR_ne_zero q q hx hx
  have hE3 : EE (q^3) ≠ 0 := qPochR_ne_zero _ _ (hpow 3 (by norm_num)) (hpow 3 (by norm_num))
  have hE4 : EE (q^4) ≠ 0 := qPochR_ne_zero _ _ (hpow 4 (by norm_num)) (hpow 4 (by norm_num))
  have hE5 : EE (q^5) ≠ 0 := qPochR_ne_zero _ _ (hpow 5 (by norm_num)) (hpow 5 (by norm_num))
  have hE12 : EE (q^12) ≠ 0 := qPochR_ne_zero _ _ (hpow 12 (by norm_num)) (hpow 12 (by norm_num))
  have hE15 : EE (q^15) ≠ 0 := qPochR_ne_zero _ _ (hpow 15 (by norm_num)) (hpow 15 (by norm_num))
  have hE20 : EE (q^20) ≠ 0 := qPochR_ne_zero _ _ (hpow 20 (by norm_num)) (hpow 20 (by norm_num))
  have hE60 : EE (q^60) ≠ 0 := qPochR_ne_zero _ _ (hpow 60 (by norm_num)) (hpow 60 (by norm_num))
  have hr0 := rowid0 q hp1 hp3 hp5 hp15 hE1 hE3 hE4 hE5 hE12 hE15 hE20 hE60
  have hr1 := rowid1 q hp1 hp3 hp5 hp15 hE1 hE3 hE4 hE5 hE12 hE15 hE20 hE60
  have hr2 := rowid2 q hp1 hp3 hp5 hp15 hE1 hE3 hE4 hE5 hE12 hE15 hE20 hE60
  have hr3 := rowid3 q hp1 hp3 hp5 hp15 hE1 hE3 hE4 hE5 hE12 hE15 hE20 hE60
  have hr4 := rowid4 q hp1 hp3 hp5 hp15 hE1 hE3 hE4 hE5 hE12 hE15 hE20 hE60
  have hr5 := rowid5 q hp1 hp3 hp5 hp15 hE1 hE3 hE4 hE5 hE12 hE15 hE20 hE60
  have hPQ := rowid_sum q hr0 hr1 hr2 hr3 hr4 hr5
  have h := RNotes.P2M.PartI.Theorem342Aux.degree3_euler q h0 h1
  have hF0 : mF8 q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 8 hE1) (pow_ne_zero 8 hE3)) (pow_ne_zero 8 hE4)) (pow_ne_zero 8 hE5))
      (pow_ne_zero 8 hE12)) (pow_ne_zero 8 hE15)) (pow_ne_zero 8 hE20)) (pow_ne_zero 8 hE60)
  change mR0 q + 5 * mR1 q - mR2 q - 3 * mR3 q - 3 * mR4 q + mR5 q = 0 at h
  rw [hPQ] at h
  exact (mul_eq_zero.mp h).resolve_left hF0


/-- The M5 relation in the ratio variables
`P = φ(q)/φ(q⁵)`, `Q = φ(q³)/φ(q¹⁵)`. -/
private theorem M5_div (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (phiR q / phiR (q^5)) * (phiR (q^3) / phiR (q^15))
      + 5 / ((phiR q / phiR (q^5)) * (phiR (q^3) / phiR (q^15)))
      = (phiR (q^3) / phiR (q^15))^2 / (phiR q / phiR (q^5))^2
        + 3 * (phiR (q^3) / phiR (q^15)) / (phiR q / phiR (q^5))
        + 3 * (phiR q / phiR (q^5)) / (phiR (q^3) / phiR (q^15))
        - (phiR q / phiR (q^5))^2 / (phiR (q^3) / phiR (q^15))^2 := by
  have hq50 : 0 < q^5 := pow_pos h0 5
  have hq51 : q^5 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have hq30 : 0 < q^3 := pow_pos h0 3
  have hq31 : q^3 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have hq150 : 0 < q^15 := pow_pos h0 15
  have hq151 : q^15 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have hq0 : 0 < q := h0
  have hq1 : q < 1 := h1
  have hpa : 0 < phiR q := (phiR_summable_pos (x := q) hq0 hq1).2
  have hpb : 0 < phiR (q^3) := (phiR_summable_pos (x := q^3) hq30 hq31).2
  have hpc : 0 < phiR (q^5) := (phiR_summable_pos (x := q^5) hq50 hq51).2
  have hpd : 0 < phiR (q^15) := (phiR_summable_pos (x := q^15) hq150 hq151).2
  set P : ℝ := phiR q / phiR (q^5) with hPdef
  set Q : ℝ := phiR (q^3) / phiR (q^15) with hQdef
  have hPne : P ≠ 0 := by rw [hPdef]; exact div_ne_zero (ne_of_gt hpa) (ne_of_gt hpc)
  have hQne : Q ≠ 0 := by rw [hQdef]; exact div_ne_zero (ne_of_gt hpb) (ne_of_gt hpd)
  have h := M5c q h0 h1
  unfold mM5expr at h
  have ha : phiR q = P * phiR (q^5) := by rw [hPdef]; field_simp [ne_of_gt hpc]
  have hb : phiR (q^3) = Q * phiR (q^15) := by rw [hQdef]; field_simp [ne_of_gt hpd]
  rw [ha, hb] at h
  have hcd : (phiR (q^5))^4 * (phiR (q^15))^4 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 4 (ne_of_gt hpc)) (pow_ne_zero 4 (ne_of_gt hpd))
  have hpoly : P^3*Q^3 + 5*P*Q - Q^4 - 3*P*Q^3 - 3*P^3*Q + P^4 = 0 := by
    have hfac : (phiR (q^5))^4 * (phiR (q^15))^4
        * (P^3*Q^3 + 5*P*Q - Q^4 - 3*P*Q^3 - 3*P^3*Q + P^4) = 0 := by
      convert h using 1
      ring
    exact (mul_eq_zero.mp hfac).resolve_left hcd
  field_simp [hPne, hQne]
  linarith

/-- The M5 relation rewritten as a quartic in `w = Q/P`, using `P² = √5`. -/
private theorem M5_w (q : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (hP2 : (phiR q / phiR (q^5))^2 = Real.sqrt 5) :
    ((phiR (q^3) / phiR (q^15)) / (phiR q / phiR (q^5)))^4
      + (3 - Real.sqrt 5) * ((phiR (q^3) / phiR (q^15)) / (phiR q / phiR (q^5)))^3
      + (3 - Real.sqrt 5) * ((phiR (q^3) / phiR (q^15)) / (phiR q / phiR (q^5))) - 1 = 0 := by
  have hq50 : 0 < q^5 := pow_pos h0 5
  have hq51 : q^5 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have hq30 : 0 < q^3 := pow_pos h0 3
  have hq31 : q^3 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have hq150 : 0 < q^15 := pow_pos h0 15
  have hq151 : q^15 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have hq0 : 0 < q := h0
  have hq1 : q < 1 := h1
  have hpa : 0 < phiR q := (phiR_summable_pos (x := q) hq0 hq1).2
  have hpb : 0 < phiR (q^3) := (phiR_summable_pos (x := q^3) hq30 hq31).2
  have hpc : 0 < phiR (q^5) := (phiR_summable_pos (x := q^5) hq50 hq51).2
  have hpd : 0 < phiR (q^15) := (phiR_summable_pos (x := q^15) hq150 hq151).2
  set P : ℝ := phiR q / phiR (q^5) with hPdef
  set Q : ℝ := phiR (q^3) / phiR (q^15) with hQdef
  set w : ℝ := Q / P with hwdef
  have hP2' : P^2 = Real.sqrt 5 := by rw [hPdef]; exact hP2
  have hPne : P ≠ 0 := by rw [hPdef]; exact div_ne_zero (ne_of_gt hpa) (ne_of_gt hpc)
  have hQne : Q ≠ 0 := by rw [hQdef]; exact div_ne_zero (ne_of_gt hpb) (ne_of_gt hpd)
  have hwne : w ≠ 0 := by rw [hwdef]; exact div_ne_zero hQne hPne
  have hQeq : Q = w * P := by rw [hwdef]; field_simp
  have hM := M5_div q h0 h1
  rw [← hPdef, ← hQdef] at hM
  rw [hQeq] at hM
  have e1 : P * (w*P) = Real.sqrt 5 * w := by
    rw [show P*(w*P) = w*P^2 by ring, hP2']; ring
  have e2 : 5 / (P * (w*P)) = Real.sqrt 5 / w := by
    rw [show P*(w*P) = w*P^2 by ring, hP2']
    have hs5 : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 5))
    field_simp [hwne, hs5]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have e3 : (w*P)^2 / P^2 = w^2 := by field_simp [hPne]
  have e4 : 3 * (w*P) / P = 3*w := by field_simp [hPne]
  have e5 : 3 * P / (w*P) = 3/w := by field_simp [hwne]
  have e6 : P^2 / (w*P)^2 = 1/w^2 := by field_simp [hwne]
  rw [e2, e1, e3, e4, e5, e6] at hM
  have hquad : w^4 + (3 - Real.sqrt 5)*w^3 + (3 - Real.sqrt 5)*w - 1 = 0 := by
    have h := hM
    field_simp [hwne] at h
    nlinarith
  exact hquad

/-- The positive root of `w⁴ + (3-√5)w³ + (3-√5)w - 1 = 0`. -/
private theorem w_value (w : ℝ) (hwpos : 0 < w)
    (hquad : w^4 + (3 - Real.sqrt 5)*w^3 + (3 - Real.sqrt 5)*w - 1 = 0) :
    w = (Real.sqrt 5 - 3 + Real.sqrt 15 - Real.sqrt 3)/2 := by
  have hfac : (w^2 + 1) * (w^2 + (3 - Real.sqrt 5)*w - 1) = 0 := by
    have h := hquad
    rw [show w^4 + (3 - Real.sqrt 5)*w^3 + (3 - Real.sqrt 5)*w - 1
          = (w^2+1)*(w^2 + (3 - Real.sqrt 5)*w - 1) by ring] at h
    exact h
  have hq : w^2 + (3 - Real.sqrt 5)*w - 1 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (by positivity)
  have h5 : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have h3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have h15 : (Real.sqrt 15)^2 = 15 := Real.sq_sqrt (by norm_num)
  have h15eq : Real.sqrt 15 = Real.sqrt 3 * Real.sqrt 5 := by
    rw [show (15:ℝ) = 3*5 by norm_num, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
  have h5lt3 : Real.sqrt 5 < 3 := by
    have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    nlinarith
  have h3lt15 : Real.sqrt 3 < Real.sqrt 15 :=
    Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (3:ℝ) < 15)
  set w0 : ℝ := (Real.sqrt 5 - 3 + Real.sqrt 15 - Real.sqrt 3)/2 with hw0def
  have hw0pos : 0 < w0 := by
    rw [hw0def]
    have hlt : 3 - Real.sqrt 5 < Real.sqrt 15 - Real.sqrt 3 := by
      have hsq : (3 - Real.sqrt 5)^2 < (Real.sqrt 15 - Real.sqrt 3)^2 := by
        nlinarith
      have h2 : 0 ≤ 3 - Real.sqrt 5 := by linarith
      have h1 : 0 ≤ Real.sqrt 15 - Real.sqrt 3 := by linarith
      have h := sq_lt_sq.mp hsq
      rwa [abs_of_nonneg h2, abs_of_nonneg h1] at h
    linarith
  have hw0quad : w0^2 + (3 - Real.sqrt 5)*w0 - 1 = 0 := by
    rw [hw0def]
    nlinarith
  by_contra hne
  have hprod : (w - w0)*(w + w0 + (3 - Real.sqrt 5)) = 0 := by nlinarith
  have hsum : w + w0 = -(3 - Real.sqrt 5) := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · linarith
  have hprod2 : w*w0 = -1 := by nlinarith
  have : 0 < w*w0 := mul_pos hwpos hw0pos
  linarith

/-- `(z^(-1/2))^2 = z⁻¹` for `z > 0`. -/
private lemma rpow_inv_half_sq (z : ℝ) (hz : 0 < z) :
    (z ^ (-1/2 : ℝ))^2 = z⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]
  norm_num
  exact Real.rpow_neg_one z

private abbrev qv : ℝ := Real.exp (-Real.pi / Real.sqrt 5)
private abbrev xv : ℝ := Real.exp (-(Real.sqrt 5 * Real.pi)/3)

/-- `P^2 = √5`, where `P = φ(q)/φ(q^5)` and `q = exp(-π/√5)`. -/
private theorem P_sq_exp : (phiR qv / phiR (qv^5))^2 = Real.sqrt 5 := by
  have hq0 : 0 < qv := Real.exp_pos _
  have hq1 : qv < 1 := by
    rw [show qv = Real.exp (-Real.pi / Real.sqrt 5) from rfl, Real.exp_lt_one_iff]
    have : 0 < Real.pi / Real.sqrt 5 := by positivity
    rw [show -Real.pi / Real.sqrt 5 = -(Real.pi / Real.sqrt 5) by ring]
    linarith
  have hq50 : 0 < qv^5 := pow_pos hq0 5
  have hq51 : qv^5 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hinv := phiR_inversion (z := 1/Real.sqrt 5) (by positivity)
  have e1 : -Real.pi * (1/Real.sqrt 5) = -Real.pi / Real.sqrt 5 := by ring
  have e2 : -Real.pi / (1/Real.sqrt 5) = -Real.pi * Real.sqrt 5 := by
    have hs : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 5))
    field_simp [hs]
  rw [e1, e2] at hinv
  have hq5 : qv^5 = Real.exp (-Real.pi * Real.sqrt 5) := by
    rw [show qv^5 = (Real.exp (-Real.pi / Real.sqrt 5))^5 from rfl, ← Real.exp_nat_mul]
    congr 1
    push_cast
    have h5 : (5:ℝ) / Real.sqrt 5 = Real.sqrt 5 := by
      rw [div_eq_iff (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 5)))]
      rw [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    rw [show (5:ℝ) * (-Real.pi / Real.sqrt 5) = -Real.pi * (5 / Real.sqrt 5) by ring, h5]
  have hphi : phiR qv = (1/Real.sqrt 5)^(-1/2 : ℝ) * phiR (qv^5) := by
    rw [hq5]
    rw [show qv = Real.exp (-Real.pi / Real.sqrt 5) from rfl]
    exact hinv
  have hratio : phiR qv / phiR (qv^5) = (1/Real.sqrt 5)^(-1/2 : ℝ) := by
    rw [hphi]
    field_simp [ne_of_gt (phiR_summable_pos hq50 hq51).2]
  rw [hratio]
  have hsq : ((1/Real.sqrt 5 : ℝ) ^ (-1/2 : ℝ))^2 = Real.sqrt 5 := by
    rw [rpow_inv_half_sq (1/Real.sqrt 5) (by positivity), one_div, inv_inv]
  exact hsq

/-- `Q^2 = (√5/3) C^2`, where `Q = φ(q^3)/φ(q^15)`, `C = φ(x)/φ(x^9)`,
`q = exp(-π/√5)`, `x = exp(-π√5/3)`. -/
private theorem Q_sq_exp :
    (phiR (qv^3) / phiR (qv^15))^2 = Real.sqrt 5 / 3 * (phiR xv / phiR (xv^9))^2 := by
  have hq0 : 0 < qv := Real.exp_pos _
  have hq1 : qv < 1 := by
    rw [show qv = Real.exp (-Real.pi / Real.sqrt 5) from rfl, Real.exp_lt_one_iff]
    have : 0 < Real.pi / Real.sqrt 5 := by positivity
    rw [show -Real.pi / Real.sqrt 5 = -(Real.pi / Real.sqrt 5) by ring]
    linarith
  have hx0 : 0 < xv := Real.exp_pos _
  have hx1 : xv < 1 := by
    rw [show xv = Real.exp (-(Real.sqrt 5 * Real.pi)/3) from rfl, Real.exp_lt_one_iff]
    have : 0 < Real.sqrt 5 * Real.pi / 3 := by positivity
    rw [show -(Real.sqrt 5 * Real.pi)/3 = -(Real.sqrt 5 * Real.pi / 3) by ring]
    linarith
  have hq30 : 0 < qv^3 := pow_pos hq0 3
  have hq31 : qv^3 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hq50 : 0 < qv^5 := pow_pos hq0 5
  have hq51 : qv^5 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hq150 : 0 < qv^15 := pow_pos hq0 15
  have hq151 : qv^15 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hx90 : 0 < xv^9 := pow_pos hx0 9
  have hx91 : xv^9 < 1 := pow_lt_one₀ hx0.le hx1 (by norm_num)
  have hinv := phiR_inversion (z := 3/Real.sqrt 5) (by positivity)
  have e1 : -Real.pi * (3/Real.sqrt 5) = -3*Real.pi/Real.sqrt 5 := by ring
  have e2 : -Real.pi / (3/Real.sqrt 5) = -(Real.sqrt 5 * Real.pi)/3 := by
    have hs : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 5))
    field_simp [hs]
  rw [e1, e2] at hinv
  have hq3 : qv^3 = Real.exp (-3*Real.pi/Real.sqrt 5) := by
    rw [show qv^3 = (Real.exp (-Real.pi / Real.sqrt 5))^3 from rfl, ← Real.exp_nat_mul]
    congr 1
    ring
  have hq5 : qv^5 = Real.exp (-Real.pi * Real.sqrt 5) := by
    rw [show qv^5 = (Real.exp (-Real.pi / Real.sqrt 5))^5 from rfl, ← Real.exp_nat_mul]
    congr 1
    push_cast
    have h5 : (5:ℝ) / Real.sqrt 5 = Real.sqrt 5 := by
      rw [div_eq_iff (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 5)))]
      rw [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    rw [show (5:ℝ) * (-Real.pi / Real.sqrt 5) = -Real.pi * (5 / Real.sqrt 5) by ring, h5]
  have hx9 : xv^9 = Real.exp (-3*Real.pi * Real.sqrt 5) := by
    rw [show xv^9 = (Real.exp (-(Real.sqrt 5 * Real.pi)/3))^9 from rfl, ← Real.exp_nat_mul]
    congr 1
    ring
  have hq15 : qv^15 = xv^9 := by
    rw [show qv^15 = (qv^5)^3 by ring, hq5, ← Real.exp_nat_mul, hx9]
    congr 1
    ring
  have hphi : phiR (qv^3) = (3/Real.sqrt 5)^(-1/2 : ℝ) * phiR xv := by
    rw [hq3]
    rw [show xv = Real.exp (-(Real.sqrt 5 * Real.pi)/3) from rfl]
    exact hinv
  have hphi15 : phiR (qv^15) = phiR (xv^9) := by rw [hq15]
  have hratio : phiR (qv^3) / phiR (qv^15) =
      (3/Real.sqrt 5)^(-1/2 : ℝ) * (phiR xv / phiR (xv^9)) := by
    rw [hphi, hphi15]
    field_simp [ne_of_gt (phiR_summable_pos hx90 hx91).2]
  rw [hratio, mul_pow]
  have hsq : ((3/Real.sqrt 5 : ℝ) ^ (-1/2 : ℝ))^2 = Real.sqrt 5 / 3 := by
    rw [rpow_inv_half_sq (3/Real.sqrt 5) (by positivity), inv_div]
  rw [hsq]

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes
open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter05.ThetaConstants
theorem solution  :
    (ch03CubicConverges ((ch03SignedRoot (-(Real.exp ((-(Real.sqrt 5)) * Real.pi)))) : ℂ)) ∧
    (ch03CubicReal (-Real.exp (-Real.sqrt 5 * Real.pi)) = (Real.sqrt 5 - 3) * (Real.sqrt 5 - Real.sqrt 3) / 4) := by
  have hroot : ch03SignedRoot (-(Real.exp ((-(Real.sqrt 5)) * Real.pi)))
      = -Real.exp (-(Real.sqrt 5 * Real.pi)/3) := by
    have h := (signed_root_exp (c := Real.sqrt 5 * Real.pi) (by positivity)).2
    rw [show (-(Real.sqrt 5)) * Real.pi = -(Real.sqrt 5 * Real.pi) by ring]
    exact h
  have hnorm : ‖(ch03SignedRoot (-(Real.exp ((-(Real.sqrt 5)) * Real.pi))) : ℂ)‖ < 1 := by
    rw [hroot]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
    rw [Real.exp_lt_one_iff]
    have : 0 < Real.sqrt 5 * Real.pi / 3 := by positivity
    linarith
  refine ⟨(entry_3_3_1_a _ hnorm).1, ?_⟩
  have hx0 : 0 < xv := Real.exp_pos _
  have hx1 : xv < 1 := by
    rw [show xv = Real.exp (-(Real.sqrt 5 * Real.pi)/3) from rfl, Real.exp_lt_one_iff]
    have : 0 < Real.sqrt 5 * Real.pi / 3 := by positivity
    rw [show -(Real.sqrt 5 * Real.pi)/3 = -(Real.sqrt 5 * Real.pi / 3) by ring]
    linarith
  have hq0 : 0 < qv := Real.exp_pos _
  have hq1 : qv < 1 := by
    rw [show qv = Real.exp (-Real.pi / Real.sqrt 5) from rfl, Real.exp_lt_one_iff]
    have : 0 < Real.pi / Real.sqrt 5 := by positivity
    rw [show -Real.pi / Real.sqrt 5 = -(Real.pi / Real.sqrt 5) by ring]
    linarith
  have hbridge := theta_bridge_real hx0 hx1
  have hP2 := P_sq_exp
  have hQ2 := Q_sq_exp
  set P : ℝ := phiR qv / phiR (qv^5) with hPdef
  set Q : ℝ := phiR (qv^3) / phiR (qv^15) with hQdef
  set w : ℝ := Q / P with hwdef
  set C : ℝ := phiR xv / phiR (xv^9) with hCdef
  have hq50 : 0 < qv^5 := pow_pos hq0 5
  have hq51 : qv^5 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hq30 : 0 < qv^3 := pow_pos hq0 3
  have hq31 : qv^3 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hq150 : 0 < qv^15 := pow_pos hq0 15
  have hq151 : qv^15 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hx90 : 0 < xv^9 := pow_pos hx0 9
  have hx91 : xv^9 < 1 := pow_lt_one₀ hx0.le hx1 (by norm_num)
  have hPpos : 0 < P := by
    rw [hPdef]
    exact div_pos (phiR_summable_pos hq0 hq1).2 (phiR_summable_pos hq50 hq51).2
  have hQpos : 0 < Q := by
    rw [hQdef]
    exact div_pos (phiR_summable_pos hq30 hq31).2 (phiR_summable_pos hq150 hq151).2
  have hCpos : 0 < C := by
    rw [hCdef]
    exact div_pos (phiR_summable_pos hx0 hx1).2 (phiR_summable_pos hx90 hx91).2
  have hPne : P ≠ 0 := ne_of_gt hPpos
  have hQne : Q ≠ 0 := ne_of_gt hQpos
  have hwpos : 0 < w := by rw [hwdef]; exact div_pos hQpos hPpos
  have hP2' : P^2 = Real.sqrt 5 := by rw [hPdef]; exact hP2
  have hQ2' : Q^2 = Real.sqrt 5 / 3 * C^2 := by rw [hQdef, hCdef]; exact hQ2
  have hw2 : w^2 = Q^2/P^2 := by rw [hwdef]; field_simp [hPne]
  have hC2 : C^2 = 3*w^2 := by
    have hs5 : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 5))
    rw [hw2, hQ2', hP2']
    field_simp [hs5]
  have hCw : C = Real.sqrt 3 * w := by
    have hsq : (Real.sqrt 3 * w)^2 = C^2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), hC2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h.symm
    · have : 0 < Real.sqrt 3 * w :=
        mul_pos (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3)) hwpos
      linarith
  have hquad : w^4 + (3 - Real.sqrt 5)*w^3 + (3 - Real.sqrt 5)*w - 1 = 0 := by
    have hP2'' : (phiR qv / phiR (qv^5))^2 = Real.sqrt 5 := by rw [← hPdef]; exact hP2'
    have h := M5_w qv hq0 hq1 hP2''
    rw [← hQdef, ← hPdef, ← hwdef] at h
    exact h
  have hwval : w = (Real.sqrt 5 - 3 + Real.sqrt 15 - Real.sqrt 3)/2 :=
    w_value w hwpos hquad
  have hCval : C = (Real.sqrt 15 - 3*Real.sqrt 3 + 3*Real.sqrt 5 - 3)/2 := by
    have h15eq : Real.sqrt 15 = Real.sqrt 3 * Real.sqrt 5 := by
      rw [show (15:ℝ) = 3*5 by norm_num, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
    rw [hCw, hwval, h15eq]
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  have hG : ch03CubicReal (-Real.exp (-Real.sqrt 5 * Real.pi)) = (1 - C)/2 := by
    unfold ch03CubicReal
    rw [hroot, Complex.ofReal_neg]
    have hb : 1 - 2 * (ch03Cubic (-((Real.exp (-(Real.sqrt 5 * Real.pi)/3) : ℝ) : ℂ))).re = C :=
      hbridge
    linarith
  rw [hG, hCval]
  have h15eq : Real.sqrt 15 = Real.sqrt 3 * Real.sqrt 5 := by
    rw [show (15:ℝ) = 3*5 by norm_num, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
  rw [h15eq]
  linear_combination (-1/4 : ℝ) * Real.mul_self_sqrt (show (0:ℝ) ≤ 5 by norm_num)
