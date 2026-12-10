-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_2_5_1_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:35:07.874434+00:00
-- url     : https://prove2.me/submissions/13cf30ae-8516-413a-ad19-762c7b95d902

import Definitions.hex_df.hex_95.Def_RamanujanLostNotebook_PartI_ch02_ch02S2
import Definitions.hex_59.hex_91.Def_RamanujanLostNotebook_PartI_ch02_ch02T2
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Mathlib
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_2_5_1_b`

Title: Theta and eta quotient identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Theorem 2.5.1, p. 77.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
private theorem e251b_nonzero (a b : ℂ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    RNotes.qPochhammerInfinity a b ≠ 0 := by
  apply RNotes.qPochhammerInfinity_ne_zero _ _ hb
  intro n
  unfold RNotes.qPochhammerFactor
  intro he
  have he' : a * b ^ n = 1 := by linear_combination -he
  have ht : ‖a * b ^ n‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc
      ‖a‖ * ‖b‖ ^ n ≤ ‖a‖ * 1 :=
        mul_le_mul_of_nonneg_left
          (pow_le_one₀ (norm_nonneg b) hb.le) (norm_nonneg a)
      _ < 1 := by simpa only [mul_one] using ha
  rw [he', norm_one] at ht
  exact (lt_irrefl 1) ht

private theorem e251b_phi (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    thetaPhi (-x) = thetaChi (-x)^2 * eulerF (x^2) := by
  have ht : thetaPhi (-x) = RNotes.ramanujanTheta (-x) (-x) := by
    unfold thetaPhi RNotes.ramanujanTheta
    apply tsum_congr
    intro n
    unfold RNotes.ramanujanThetaTerm
    rw [← pow_add]
    congr 1
    have hF := RNotes.thetaForwardExponent_cast n
    have hB := RNotes.thetaBackwardExponent_cast n
    unfold RNotes.thetaForwardInteger at hF
    unfold RNotes.thetaBackwardInteger at hB
    have hdF : (2 : ℤ) ∣ n * (n + 1) :=
      Int.two_dvd_mul_add_one n
    have hdB : (2 : ℤ) ∣ n * (n - 1) := by
      convert Int.two_dvd_mul_add_one (n - 1) using 1 <;> ring
    have hF2 : 2 * (RNotes.thetaForwardExponent n : ℤ) = n * (n + 1) := by
      obtain ⟨k, hk⟩ := hdF
      rw [hk] at hF ⊢
      omega
    have hB2 : 2 * (RNotes.thetaBackwardExponent n : ℤ) = n * (n - 1) := by
      obtain ⟨k, hk⟩ := hdB
      rw [hk] at hB ⊢
      omega
    apply Int.ofNat_inj.mp
    push_cast
    by_cases hn : 0 ≤ n
    · rw [abs_of_nonneg hn]
      nlinarith only [hF2, hB2]
    · rw [abs_of_neg (lt_of_not_ge hn)]
      nlinarith only [hF2, hB2]
  rw [ht, RNotes.ramanujanTheta_eq_thetaProduct _ _
    (neg_ne_zero.mpr hx0) (neg_ne_zero.mpr hx0) (by
      rw [norm_mul, norm_neg]
      nlinarith [norm_nonneg x])]
  unfold RNotes.ramanujanThetaProduct thetaChi eulerF
  simp only [neg_neg, neg_sq, neg_mul_neg]
  simp only [pow_two, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor, qPochInf]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (z : ℂ) (hz : z.re < 0) :
    let q0 : ℂ := Complex.exp (z);
    let r0 : ℂ := Complex.exp ((z / 5));
    (((r0 * r0) * eulerF ((q0 ^ 10)))) ≠ 0 ∧
    (thetaPhi ((-Complex.exp ((5 * z))))) ≠ 0 ∧
    (thetaChi ((-Complex.exp ((5 * z))))) ≠ 0 ∧
    ((ch02T2 (z) ^ 2)) ≠ 0 ∧
    (eulerF ((r0 * r0)) / ((r0 * r0) * eulerF ((q0 ^ 10)))) =
      (ch02S2 (z) / (ch02T2 (z) ^ 2)) := by
  dsimp only
  let r : ℂ := Complex.exp (z/5)
  let s : ℂ := Complex.exp (5*z)
  have hr : ‖r‖ < 1 := by
    dsimp [r]
    rw [Complex.norm_exp]
    apply Real.exp_lt_one_iff.mpr
    have he : (z/5).re = z.re/5 := by simp
    rw [he]
    linarith
  have hs : ‖s‖ < 1 := by
    dsimp [s]
    rw [Complex.norm_exp]
    apply Real.exp_lt_one_iff.mpr
    simp [Complex.mul_re]
    linarith
  have hr0 : r ≠ 0 := Complex.exp_ne_zero _
  have hs0 : s ≠ 0 := Complex.exp_ne_zero _
  have hr2 : ‖r^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg r) hr (by decide)
  have hs2 : ‖s^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg s) hs (by decide)
  have hcr : thetaChi (-r) ≠ 0 := by
    unfold thetaChi
    rw [neg_neg, neg_sq]
    exact e251b_nonzero r (r^2) hr hr2
  have hcs : thetaChi (-s) ≠ 0 := by
    unfold thetaChi
    rw [neg_neg, neg_sq]
    exact e251b_nonzero s (s^2) hs hs2
  have hfs : eulerF (s^2) ≠ 0 :=
    e251b_nonzero (s^2) (s^2) hs2 hs2
  have hpr := e251b_phi r hr hr0
  have hps := e251b_phi s hs hs0
  have hp : thetaPhi (-s) ≠ 0 := by
    rw [hps]
    exact mul_ne_zero (pow_ne_zero _ hcs) hfs
  have he : Complex.exp z ^ 10 = s^2 := by
    dsimp [s]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast <;> ring
  change (r*r*eulerF (Complex.exp z ^ 10)) ≠ 0 ∧
    thetaPhi (-s) ≠ 0 ∧ thetaChi (-s) ≠ 0 ∧
    ch02T2 z ^ 2 ≠ 0 ∧ _
  rw [he]
  have ht : ch02T2 z = r * thetaChi (-r) / thetaChi (-s) := rfl
  refine ⟨mul_ne_zero (mul_ne_zero hr0 hr0) hfs, hp, hcs, ?_, ?_⟩
  · rw [ht]
    exact pow_ne_zero _ (div_ne_zero (mul_ne_zero hr0 hcr) hcs)
  · change eulerF (r*r)/(r*r*eulerF (s^2)) =
      (thetaPhi (-r)/thetaPhi (-s))/(ch02T2 z)^2
    rw [ht, hpr, hps, show r*r=r^2 by ring]
    field_simp [hr0, hcr, hcs, hfs] <;> ring
