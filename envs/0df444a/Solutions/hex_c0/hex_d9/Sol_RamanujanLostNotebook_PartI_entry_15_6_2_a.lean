-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_15_6_2_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:04:04.713744+00:00
-- url     : https://prove2.me/submissions/641a5fb4-1307-46d2-ae49-9241dee05c7a

import Definitions.hex_55.hex_d3.Def_RamanujanLostNotebook_PartI_ch15_ch15Epsilon
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_ea.hex_c5.Def_RamanujanLostNotebook_PartI_ch15_ch15G
import Definitions.hex_04.hex_23.Def_RamanujanLostNotebook_PartI_ch15_ch15Lambda
import Definitions.hex_6d.hex_e7.Def_RamanujanLostNotebook_PartI_ch15_ch15U
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_7c.hex_14.Def_RNotes_PartI_Chapter02_EtaRealInversion
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_15_6_2_a`

Title: Evaluation of G at the self-dual nome.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.6.2, p. 344, eq. (i).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter02 (qPochR qPochR_pos)
open RNotes.PartI.Chapter02.T1RRAnalytic (poch_cast rr_fifth_real)
open RNotes.PartI.Chapter03.RRThetaBridge
  (rrUnitR rrUnitR_cast rrUnitR_pos R_eq_rrUnit)
open RNotes.PartIII.Chapter06

private theorem ch15F_eq_real_1562a (q : ℝ) (hq : |q| < 1) :
    ch15F q = qPochR q q := by
  change (RNotes.qPochhammerInfinity (q : ℂ) (q : ℂ)).re = _
  rw [← poch_cast q q hq, Complex.ofReal_re]

private theorem ch15F_pos_1562a (q : ℝ) (hq : |q| < 1) :
    0 < ch15F q := by
  rw [ch15F_eq_real_1562a q hq]
  exact qPochR_pos q q hq hq

private theorem ch15U_eq_unit_1562a (q : ℝ) (hq : |q| < 1) :
    ch15U q = Real.rpow q (1 / 5 : ℝ) * rrUnitR q := by
  have hc := rrUnitR_cast q hq
  change (rrUnitR q : ℂ) =
    (qPochInf (q : ℂ) ((q : ℂ)^5) *
      qPochInf ((q : ℂ)^4) ((q : ℂ)^5)) /
    (qPochInf ((q : ℂ)^2) ((q : ℂ)^5) *
      qPochInf ((q : ℂ)^3) ((q : ℂ)^5)) at hc
  unfold ch15U
  rw [← hc, Complex.ofReal_re]

private theorem ch15U_pos_1562a (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < ch15U q := by
  have hq : |q| < 1 := by simpa only [abs_of_pos h0] using h1
  rw [ch15U_eq_unit_1562a q hq]
  exact mul_pos (Real.rpow_pos_of_pos h0 _) (rrUnitR_pos q hq)

/-- The positive imaginary axis version of the product formula for eta,
with the vendored F, not the alternating nome used in EtaRealInversion.F. -/
private theorem eta_imag_1562a (t : ℝ) (ht : 0 < t) :
    ModularForm.eta ((t : ℂ) * Complex.I) =
      ((Real.exp (-Real.pi * t / 12) *
        ch15F (Real.exp (-2 * Real.pi * t)) : ℝ) : ℂ) := by
  have hneg : -2 * Real.pi * t < 0 := by
    nlinarith only [mul_pos Real.pi_pos ht]
  have hx : |Real.exp (-2 * Real.pi * t)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr hneg
  have hqarg : 2 * (Real.pi : ℂ) * Complex.I * ((t : ℂ) * Complex.I) =
      ((-2 * Real.pi * t : ℝ) : ℂ) := by
    calc
      _ = 2 * (Real.pi : ℂ) * (t : ℂ) * (Complex.I * Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; push_cast <;> ring
  have hparg : (Real.pi : ℂ) * Complex.I * ((t : ℂ) * Complex.I) / 12 =
      ((-Real.pi * t / 12 : ℝ) : ℂ) := by
    calc
      _ = (Real.pi : ℂ) * (t : ℂ) * (Complex.I * Complex.I) / 12 := by ring
      _ = _ := by rw [Complex.I_mul_I]; push_cast <;> ring
  have hq : EtaProductPhase.q ((t : ℂ) * Complex.I) =
      (Real.exp (-2 * Real.pi * t) : ℂ) := by
    rw [EtaProductPhase.q, hqarg, ← Complex.ofReal_exp]
  have hp : Complex.exp ((Real.pi : ℂ) * Complex.I *
      ((t : ℂ) * Complex.I) / 12) =
      (Real.exp (-Real.pi * t / 12) : ℂ) := by
    rw [hparg, ← Complex.ofReal_exp]
  rw [EtaSTTransform.eta_eq_etaProduct, EtaProductPhase.etaProduct,
    hp, hq,
    RNotes.PartI.Chapter02.EtaRealInversion.eulerProduct_ofReal _ hx,
    ch15F_eq_real_1562a _ hx]
  push_cast <;> rfl

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter02 (qPochR qPochR_pos)
open RNotes.PartI.Chapter02.T1RRAnalytic (poch_cast rr_fifth_real)
open RNotes.PartI.Chapter03.RRThetaBridge
  (rrUnitR rrUnitR_cast rrUnitR_pos R_eq_rrUnit)
open RNotes.PartIII.Chapter06
theorem solution  :
    ch15G (Real.exp (-2 * Real.pi / Real.sqrt 5)) =
      4 * Real.rpow ch15Epsilon (5 / 2 : ℝ) := by
  let s : ℝ := Real.sqrt 5
  let q : ℝ := Real.exp (-2 * Real.pi / s)
  change ch15G q = 4 * Real.rpow ch15Epsilon (5 / 2 : ℝ)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hs2 : s^2 = 5 := Real.sq_sqrt (by norm_num)
  have hs3 : s^3 = 5*s := by
    calc
      s^3 = s^2*s := by ring
      _ = _ := by rw [hs2]
  have hs4 : s^4 = 25 := by
    calc
      s^4 = (s^2)^2 := by ring
      _ = 25 := by rw [hs2]; norm_num
  have hs5 : s^5 = 25*s := by
    calc
      s^5 = s^4*s := by ring
      _ = _ := by rw [hs4]
  have h5s : 5/s = s := by
    apply (div_eq_iff hs0.ne').2
    nlinarith only [hs2]
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    change Real.exp (-2 * Real.pi / s) < 1
    exact Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hs0)
  have hq50 : 0 < q^5 := pow_pos hq0 _
  have hq51 : q^5 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hqabs : |q| < 1 := by simpa only [abs_of_pos hq0] using hq1
  have hq5abs : |q^5| < 1 := by simpa only [abs_of_pos hq50] using hq51
  have hf0 := ch15F_pos_1562a q hqabs
  have hf50 := ch15F_pos_1562a (q^5) hq5abs
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hinv : -1 / ((s : ℂ) * Complex.I) =
      ((1/s : ℝ) : ℂ) * Complex.I := by
    push_cast
    apply (div_eq_iff (mul_ne_zero hsc Complex.I_ne_zero)).2
    calc
      (-1 : ℂ) = Complex.I * Complex.I := Complex.I_mul_I.symm
      _ = (1 / (s : ℂ) * Complex.I) * ((s : ℂ) * Complex.I) := by
        field_simp [hsc] <;> ring
  have hmulI : -Complex.I * ((s : ℂ) * Complex.I) = (s : ℂ) := by
    calc
      _ = -(s : ℂ) * (Complex.I * Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  have hz : (s : ℂ) * Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < ((s : ℂ) * Complex.I).im
    simpa [Complex.mul_im] using hs0
  have heta := EtaSTTransform.eta_S hz
  change ModularForm.eta (-1 / ((s : ℂ) * Complex.I)) =
    EtaSPhase.sFactor ((s : ℂ) * Complex.I) *
      ModularForm.eta ((s : ℂ) * Complex.I) at heta
  have heta2 := congrArg (fun w : ℂ => w^2) heta
  change ModularForm.eta (-1 / ((s : ℂ) * Complex.I))^2 =
    (EtaSPhase.sFactor ((s : ℂ) * Complex.I) *
      ModularForm.eta ((s : ℂ) * Complex.I))^2 at heta2
  rw [hinv, mul_pow, EtaSPhase.sFactor_sq, hmulI,
    eta_imag_1562a (1/s) (one_div_pos.mpr hs0),
    eta_imag_1562a s hs0] at heta2
  have hreal :
      (Real.exp (-Real.pi * (1/s) / 12) *
        ch15F (Real.exp (-2 * Real.pi * (1/s))))^2 =
      s * (Real.exp (-Real.pi * s / 12) *
        ch15F (Real.exp (-2 * Real.pi * s)))^2 := by
    exact_mod_cast heta2
  have hnome : Real.exp (-2 * Real.pi * (1/s)) = q := by
    dsimp [q]
    congr 1
    ring
  have hnome5 : Real.exp (-2 * Real.pi * s) = q^5 := by
    dsimp [q]
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num only [Nat.cast_ofNat]
    calc
      -2 * Real.pi * s = -2 * Real.pi * (5/s) := by rw [h5s]
      _ = 5 * (-2 * Real.pi / s) := by ring
  rw [hnome, hnome5] at hreal
  let A : ℝ := Real.exp (-Real.pi * (1/s) / 12)
  let B : ℝ := Real.exp (-Real.pi * s / 12)
  change (A * ch15F q)^2 = s * (B * ch15F (q^5))^2 at hreal
  have hA0 : A ≠ 0 := (Real.exp_pos _).ne'
  have hBA : B^6 = A^6 * q := by
    dsimp [A, B, q]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    norm_num only [Nat.cast_ofNat]
    calc
      6 * (-Real.pi * s / 12) =
          6 * (-Real.pi * (5/s) / 12) := by rw [h5s]
      _ = 6 * (-Real.pi * (1/s) / 12) + -2 * Real.pi / s := by ring
  have h6 : A^6 * ch15F q^6 = s^3 * (B^6 * ch15F (q^5)^6) := by
    calc
      _ = ((A * ch15F q)^2)^3 := by ring
      _ = (s * (B * ch15F (q^5))^2)^3 := by rw [hreal]
      _ = _ := by ring
  have hratio : ch15F q^6 = (5*s) * (q * ch15F (q^5)^6) := by
    apply mul_left_cancel₀ (pow_ne_zero 6 hA0)
    calc
      _ = s^3 * (B^6 * ch15F (q^5)^6) := h6
      _ = _ := by rw [hs3, hBA]; ring
  have hquot : ch15F q^6 / (q * ch15F (q^5)^6) = 5*s := by
    exact (div_eq_iff (mul_ne_zero hq0.ne' (pow_ne_zero 6 hf50.ne'))).2 hratio
  have hlam : ch15Lambda q = 1 / (5*s) := by
    unfold ch15Lambda
    apply (div_eq_div_iff (pow_ne_zero 6 hf0.ne')
      (mul_ne_zero (by norm_num : (5 : ℝ) ≠ 0) hs0.ne')).2
    nlinarith only [hratio]
  have hlam0 : 0 < ch15Lambda q := by
    rw [hlam]
    positivity
  have hUeq : ch15U q = RNotes.PartI.Chapter02.R q := by
    calc
      ch15U q = Real.rpow q (1 / 5 : ℝ) * rrUnitR q :=
        ch15U_eq_unit_1562a q hqabs
      _ = RNotes.PartI.Chapter02.R q := by
        simpa only [Real.rpow_eq_pow] using (R_eq_rrUnit q hq0 hq1).symm
  have hRR := rr_fifth_real q hq0 hq1
  change 1 / (RNotes.PartI.Chapter02.R q)^5 -
    (RNotes.PartI.Chapter02.R q)^5 - 11 =
      qPochR q q ^ 6 / (q * qPochR (q^5) (q^5)^6) at hRR
  rw [← hUeq, ← ch15F_eq_real_1562a q hqabs,
    ← ch15F_eq_real_1562a (q^5) hq5abs, hquot] at hRR
  let v : ℝ := ch15U q ^ 5
  have hv : 0 < v := pow_pos (ch15U_pos_1562a q hq0 hq1) _
  change 1/v - v - 11 = 5*s at hRR
  have hvdiff : 1/v - v = 11 + 5*s := by linarith only [hRR]
  have hvcancel : v * (1/v) = 1 := by field_simp [hv.ne']
  have hsum : (v + 1/v)^2 = (11 + 5*s)^2 + 4 := by
    calc
      _ = (1/v - v)^2 + 4 := by nlinarith only [hvcancel]
      _ = _ := by rw [hvdiff]
  have heps0 : 0 < ch15Epsilon := by
    unfold ch15Epsilon
    positivity
  have heps5 : ch15Epsilon^5 = (11 + 5*s)/2 := by
    change ((s+1)/2)^5 = _
    calc
      _ = (s^5 + 5*s^4 + 10*s^3 + 10*s^2 + 5*s + 1)/32 := by ring
      _ = _ := by rw [hs5, hs4, hs3, hs2]; ring
  have hGsq : ch15G q ^ 2 = 16 * ch15Epsilon^5 := by
    change (2 * Real.sqrt (ch15Lambda q) * (v + 1/v))^2 = _
    rw [mul_pow, mul_pow, Real.sq_sqrt hlam0.le, hsum, hlam, heps5]
    field_simp [hs0.ne'] <;> nlinarith only [hs2]
  have hG0 : 0 < ch15G q := by
    change 0 < 2 * Real.sqrt (ch15Lambda q) * (v + 1/v)
    exact mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 hlam0))
      (add_pos hv (one_div_pos.mpr hv))
  have hrpow : (Real.rpow ch15Epsilon (5/2 : ℝ))^2 = ch15Epsilon^5 := by
    change (ch15Epsilon ^ (5/2 : ℝ)) ^ (2 : ℕ) = ch15Epsilon ^ (5 : ℕ)
    calc
      _ = ch15Epsilon ^ ((5/2 : ℝ) * (2 : ℝ)) :=
        (Real.rpow_mul_natCast heps0.le (5/2 : ℝ) 2).symm
      _ = ch15Epsilon ^ (5 : ℝ) := by norm_num
      _ = _ := Real.rpow_natCast ch15Epsilon 5
  have htarget : (4 * Real.rpow ch15Epsilon (5/2 : ℝ))^2 =
      16 * ch15Epsilon^5 := by
    rw [mul_pow, hrpow]
    norm_num
  have htarget0 : 0 < 4 * Real.rpow ch15Epsilon (5/2 : ℝ) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos heps0 _)
  have hprod :
      (ch15G q - 4 * Real.rpow ch15Epsilon (5/2 : ℝ)) *
        (ch15G q + 4 * Real.rpow ch15Epsilon (5/2 : ℝ)) = 0 := by
    nlinarith only [hGsq, htarget]
  rcases mul_eq_zero.mp hprod with h | h
  · linarith only [h]
  · exact False.elim ((add_pos hG0 htarget0).ne' h)
