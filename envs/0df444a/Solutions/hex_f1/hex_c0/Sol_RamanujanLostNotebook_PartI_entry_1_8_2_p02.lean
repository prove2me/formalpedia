-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_8_2_p02
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T22:29:12.519064+00:00
-- url     : https://prove2.me/submissions/c4542e52-7c5b-49a2-b8c0-37bf1ad071e8

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Mathlib
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_f9.hex_9d.Def_RNotes_PartI_Chapter02_Entry_2_5_1
import Definitions.hex_a0.hex_91.Def_RNotes_PartI_Chapter02_T1RRAlgebra
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_8_2_p02`

Title: Theta ratio in k 2.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.8.2, p. 35, eq. (ii).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.T1RRAnalytic

private lemma e182_exp_log_nat (q : ℝ) (hq : 0 < q) (n : ℕ) :
    Complex.exp ((n:ℂ)*(Real.log q:ℂ)) = (q:ℂ)^n := by
  rw [Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log hq]

private lemma e182_R_bridge (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ch1R (Real.log q:ℂ) = (R q:ℂ) := by
  have hroot : Complex.exp ((Real.log q:ℂ)/5) =
      ((q^((1:ℝ)/5):ℝ):ℂ) := by
    rw [Real.rpow_def_of_pos h0, Complex.ofReal_exp]
    push_cast
    congr 1 <;> ring
  have hbase : Complex.exp (Real.log q:ℂ) = (q:ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log h0]
  have h5 : |q^5| < 1 := abs_pow_lt q h0 h1 5 (by decide)
  have he5 : Complex.exp (5*(Real.log q:ℂ)) = (q:ℂ)^5 := by
    simpa using (e182_exp_log_nat q h0 5)
  have he4 : Complex.exp (4*(Real.log q:ℂ)) = (q:ℂ)^4 := by
    simpa using (e182_exp_log_nat q h0 4)
  have he2 : Complex.exp (2*(Real.log q:ℂ)) = (q:ℂ)^2 := by
    simpa using (e182_exp_log_nat q h0 2)
  have he3 : Complex.exp (3*(Real.log q:ℂ)) = (q:ℂ)^3 := by
    simpa using (e182_exp_log_nat q h0 3)
  unfold ch1R
  rw [hroot,hbase,he5,he4,he2,he3]
  rw [R_product q h0 h1]
  unfold unit
  simp only [Complex.ofReal_mul,Complex.ofReal_div]
  rw [poch_cast q (q^5) h5,poch_cast (q^4) (q^5) h5,
    poch_cast (q^2) (q^5) h5,poch_cast (q^3) (q^5) h5]
  simp only [Complex.ofReal_pow]
  unfold qPochInf RNotes.qPochhammerInfinity RNotes.qPochhammerFactor
  ring


private theorem e182_k_bridge (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ch1R (Real.log q : ℂ) *
        (ch1R (2 * (Real.log q : ℂ))) ^ 2 =
      (RNotes.PartI.Chapter02.T1RRAnalytic.k q : ℂ) := by
  have hq20 : 0 < q ^ 2 := pow_pos h0 _
  have hq21 : q ^ 2 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  have hlog : (Real.log (q ^ 2) : ℂ) = 2 * (Real.log q : ℂ) := by
    rw [Real.log_pow]
    push_cast
    ring
  have hR2 := e182_R_bridge (q ^ 2) hq20 hq21
  rw [hlog] at hR2
  rw [e182_R_bridge q h0 h1, hR2]
  unfold RNotes.PartI.Chapter02.T1RRAnalytic.k
  push_cast
  rfl

private theorem e182_psi_ratio (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (RNotes.PartI.Chapter02.Entry_2_5_1.s1 q /
      RNotes.PartI.Chapter02.Entry_2_5_1.t1 q ^ 3)^2 =
      (1 + RNotes.PartI.Chapter02.T1RRAnalytic.k q -
        RNotes.PartI.Chapter02.T1RRAnalytic.k q ^ 2) /
        RNotes.PartI.Chapter02.T1RRAnalytic.k q := by
  let k : ℝ := RNotes.PartI.Chapter02.T1RRAnalytic.k q
  let s : ℝ := RNotes.PartI.Chapter02.Entry_2_5_1.s1 q
  let t : ℝ := RNotes.PartI.Chapter02.Entry_2_5_1.t1 q
  let U : ℝ := k * ((1 - k) / (1 + k)) ^ 2
  let V : ℝ := k ^ 2 / ((1 - k) / (1 + k))
  let P : ℝ := s / t
  let Q : ℝ := s / t ^ 2
  have hk : 0 < k := RNotes.PartI.Chapter02.T1RRAnalytic.k_pos q h0 h1
  have hk1 : k < 1 := RNotes.PartI.Chapter02.T1RRAnalytic.k_lt_one q h0 h1
  have ht : 0 < t := RNotes.PartI.Chapter02.Entry_2_5_1.t1_pos251 q h0 h1
  have hs : 0 < s := RNotes.PartI.Chapter02.Entry_2_5_1.s1_pos251 q h0 h1
  have hP : 0 < P := div_pos hs ht
  have hQ : 0 < Q := div_pos hs (pow_pos ht 2)
  have hq20 : 0 < q ^ 2 := pow_pos h0 _
  have hq21 : q ^ 2 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  obtain ⟨_, _, hu, hv⟩ :=
    RNotes.PartI.Chapter02.T1RRAnalytic.k_parameterization q h0 h1
  have hU : U = RNotes.PartI.Chapter02.R q ^ 5 := by
    dsimp [U, k]
    exact hu.symm
  have hV : V = RNotes.PartI.Chapter02.R (q ^ 2) ^ 5 := by
    dsimp [V, k]
    exact hv.symm
  have hP1 :
      P = RNotes.PartI.Chapter02.T1RRAnalytic.E q /
        (q ^ ((1 : ℝ) / 6) *
          RNotes.PartI.Chapter02.T1RRAnalytic.E (q ^ 5)) := by
    simpa only [P, s, t, RNotes.PartI.Chapter02.f, neg_neg,
      RNotes.PartI.Chapter02.T1RRAnalytic.E] using
      (RNotes.PartI.Chapter02.Entry_2_5_1.part01 q h0 h1).symm
  have hQ1 :
      Q = RNotes.PartI.Chapter02.T1RRAnalytic.E (q ^ 2) /
        (q ^ ((1 : ℝ) / 3) *
          RNotes.PartI.Chapter02.T1RRAnalytic.E (q ^ 10)) := by
    simpa only [Q, s, t, RNotes.PartI.Chapter02.f, neg_neg,
      RNotes.PartI.Chapter02.T1RRAnalytic.E] using
      (RNotes.PartI.Chapter02.Entry_2_5_1.part02 q h0 h1).symm
  have hroot : (q ^ ((1 : ℝ) / 6)) ^ 6 = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    norm_num
  have hroot2 : (q ^ ((1 : ℝ) / 3)) ^ 6 = q ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    norm_num
  have hP6 : P ^ 6 = 1 / U - U - 11 := by
    rw [hP1, div_pow, mul_pow, hroot, hU]
    simpa only [RNotes.PartI.Chapter02.T1RRAnalytic.E] using
      (RNotes.PartI.Chapter02.T1RRAnalytic.rr_fifth_real q h0 h1).symm
  have hQ6 : Q ^ 6 = 1 / V - V - 11 := by
    rw [hQ1, div_pow, mul_pow, hroot2, hV]
    have he : (q ^ 2) ^ 5 = q ^ 10 := by ring
    simpa only [RNotes.PartI.Chapter02.T1RRAnalytic.E, he] using
      (RNotes.PartI.Chapter02.T1RRAnalytic.rr_fifth_real (q ^ 2) hq20 hq21).symm
  have hred :=
    RNotes.PartI.Chapter02.T1RRAlgebra.reduced
      k t s U V P Q hk hk1 ht hs hP hQ
      (by rfl) (by rfl) hP6 hQ6 (by rfl) (by rfl)
  obtain ⟨hw, hw4, hT, hS⟩ := hred
  have hg : 0 < 1 - 4 * RNotes.PartI.Chapter02.T1RRAlgebra.W k := by linarith
  have hz : 1 - k^2 ≠ 0 := by
    have hh : 0 < (1-k)*(1+k) := mul_pos (by linarith) (by positivity)
    nlinarith
  have hwp : 1 + RNotes.PartI.Chapter02.T1RRAlgebra.W k ≠ 0 := by positivity
  change (s / t^3)^2 = (1+k-k^2)/k
  rw [div_pow, show (t^3)^2=t^6 by ring, hS, hT]
  field_simp [hw.ne', hg.ne', hwp, hk.ne']
  unfold RNotes.PartI.Chapter02.T1RRAlgebra.W RNotes.PartI.Chapter02.T1RRAlgebra.Z
  field_simp [hz]
  <;> ring

private theorem e182_psi (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    thetaPsi (x : ℂ) = (RNotes.PartI.Chapter02.psi x : ℂ) := by
  have hx : |x| < 1 := by simpa [abs_of_pos hx0] using hx1
  have hx2 : |x^2| < 1 := abs_pow_lt x hx0 hx1 2 (by decide)
  have hc : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have he : thetaPsi (x : ℂ) = RNotes.PartII.Chapter01.Entry_1_6_6.psi (x : ℂ) := by
    unfold thetaPsi RNotes.PartII.Chapter01.Entry_1_6_6.psi
      RNotes.PartII.Chapter01.Entry_1_6_6.psiTerm
    apply tsum_congr
    intro n
    congr 1
  rw [he, RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct _ hc]
  have ha := RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast (x^2) (x^2) hx2
  have hb := RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast (-x) x hx
  simp only [Complex.ofReal_pow, Complex.ofReal_neg, RNotes.PartI.Chapter03.poch] at ha hb
  rw [← ha, ← hb]
  have hi := eq_inv_of_mul_eq_one_left (qPochR_euler x hx)
  rw [hi]
  simp [RNotes.PartI.Chapter02.psi, div_eq_mul_inv]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.T1RRAnalytic
theorem solution (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (hk : ((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)).re ≤ Real.sqrt 5 - 2) (hden1 : (thetaPsi (((q : ℂ) ^ 5))) ≠ 0) (hden2 : ((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)) ≠ 0) :
    (((thetaPsi ((q : ℂ))) ^ 2) / ((q : ℂ) * ((thetaPsi (((q : ℂ) ^ 5))) ^ 2))) = (((1 + ((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2))) - (((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)) ^ 2)) / ((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2))) := by
  have hq50 : 0 < q^5 := pow_pos h0 _
  have hq51 : q^5 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  have hr := e182_psi_ratio q h0 h1
  rw [← RNotes.PartI.Chapter02.Entry_2_5_1.part03 q h0 h1] at hr
  rw [div_pow, mul_pow, Real.sq_sqrt h0.le] at hr
  have hc := congrArg (fun x : ℝ => (x : ℂ)) hr
  push_cast at hc
  have hp5 := e182_psi (q^5) hq50 hq51
  simp only [Complex.ofReal_pow] at hp5
  rw [e182_psi q h0 h1, hp5, e182_k_bridge q h0 h1]
  simpa only [Complex.ofReal_pow] using hc
