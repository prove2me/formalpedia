-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_2_5_1_d_complex
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-08T22:40:35.468929+00:00
-- url     : https://prove2.me/submissions/d7fd00f5-d433-4ed3-80df-93ce94634c40

import Definitions.hex_a2.hex_e0.Def_RamanujanLostNotebook_PartI_ch02_ch02S1
import Definitions.hex_44.hex_7f.Def_RamanujanLostNotebook_PartI_ch02_ch02T1
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_f9.hex_9d.Def_RNotes_PartI_Chapter02_Entry_2_5_1
import Definitions.hex_7b.hex_c6.Def_RNotes_PartI_Chapter02_RRClassInvariantCore
import Definitions.hex_3f.hex_5a.Def_RNotes_PartI_Chapter11_Entry_11_3_2_Proof
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_2_5_1_d_complex`

Title: Complex quartic for the first theta ratio.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.5.1, p. 77, quartic in the proof of Entry 2.5.1(iv), p.77.
Follows from: only in part, from `RNotes.PartI.Chapter02.Entry_2_5_1.part04_quartic`. rnote `part04_quartic` proves s1^4 - (1 + t1^6) s1^2 + 5 t1^6 = 0 for real 0<q<1 (the book's quartic on p.77, same polynomial as the node). Confidence high on the mathematics; node's complex domain Re z<0 is not covered.
Difference: the node is a complex-variable statement (`z : ℂ`, `z.re < 0`, `q = Complex.exp z`, `q^(1/6) = Complex.exp (z / 6)`); the rnote theorem is for real `0 < q < 1` only (positive real rpow), so the complex half of the node is not covered
Difference: platform `thetaPhi` is the `tsum` over ℤ of `q ^ (n.natAbs ^ 2)` while rnote `phi x = qPochR (-x) (-x) / qPochR x (-x)` is a real product (equality is the Jacobi triple product, not checked here); platform `thetaChi (-x) = qPochInf x (x ^ 2)` and `eulerF q = qPochInf q q` are complex `tprod`s, rnote `chi`/`f` are real `qPochR` products (`RRThetaBridge.qPochR_cast` style cast needed)
Difference: extra conjuncts `thetaChi (-exp (5 z)) ≠ 0` and `thetaPhi (-exp (5 z)) ≠ 0` in the node; rnote has none
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter02.RRClassInvariantCore

private theorem entry251dc_phi (x : ℂ) :
    thetaPhi x = RNotes.ramanujanTheta x x := by
  calc
    thetaPhi x = RNotes.PartI.Chapter11.phi x := by
      unfold thetaPhi RNotes.PartI.Chapter11.phi
      apply tsum_congr
      intro n
      have hn : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
        push_cast
        exact sq_abs n
      rw [← zpow_natCast, hn]
    _ = _ := RNotes.PartI.Chapter11.Entry_11_3_2_Proof.phi_eq_theta x

private theorem entry251dc_disk_pow (q : ℂ) (hq : ‖q‖ < 1)
    (n : ℕ) (hn : n ≠ 0) : ‖q ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hn

private theorem entry251dc_chi_Cc (q : ℂ) :
    thetaChi (-q) = Cc (-q) := by
  simp only [thetaChi, Cc, neg_neg, neg_sq]
  rfl

private theorem entry251dc_phi_prod (q : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) :
    thetaPhi (-q) = Bc (-q) * Cc (-q) ^ 2 := by
  have hq2 : ‖q ^ 2‖ < 1 :=
    entry251dc_disk_pow q hq 2 (by norm_num)
  have hprod : ‖(-q) * (-q)‖ < 1 := by
    simpa only [show (-q) * (-q) = q ^ 2 by ring] using hq2
  have hp := RNotes.ramanujanTheta_eq_thetaProduct
    (-q) (-q) (neg_ne_zero.mpr hq0) (neg_ne_zero.mpr hq0) hprod
  rw [entry251dc_phi, hp]
  unfold RNotes.ramanujanThetaProduct Bc Cc
  simp only [neg_neg, neg_mul_neg, neg_sq, pow_two]
  ring

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter02.RRClassInvariantCore
theorem solution (z : ℂ) (hz : z.re < 0) :
    thetaChi (-Complex.exp (5 * z)) ≠ 0 ∧
    thetaPhi (-Complex.exp (5 * z)) ≠ 0 ∧
    (
  let t := ch02T1 z
  let s := ch02S1 z
  s ^ 4 - (1 + t ^ 6) * s ^ 2 + 5 * t ^ 6 = 0
    ) := by
  let q : ℂ := Complex.exp z
  let r : ℂ := Complex.exp (z / 6)
  have hq0 : q ≠ 0 := by
    dsimp [q]
    exact Complex.exp_ne_zero _
  have hq : ‖q‖ < 1 := by
    dsimp [q]
    rw [Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr hz
  have hq5 : ‖q ^ 5‖ < 1 :=
    entry251dc_disk_pow q hq 5 (by norm_num)
  have hq10 : ‖q ^ 10‖ < 1 :=
    entry251dc_disk_pow q hq 10 (by norm_num)
  have hq5exp : Complex.exp (5 * z) = q ^ 5 := by
    dsimp [q]
    rw [← Complex.exp_nat_mul]
    congr 1 <;> ring
  have hr6 : r ^ 6 = q := by
    dsimp [r, q]
    rw [← Complex.exp_nat_mul]
    congr 1 <;> ring
  have hneg5 : (-q) ^ 5 = -(q ^ 5) := by ring
  have hBc5 : Bc (-(q ^ 5)) ≠ 0 := by
    unfold Bc
    simpa only [neg_sq, show (q ^ 5) ^ 2 = q ^ 10 by ring] using
      RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 10) (q ^ 10) hq10 hq10
  have hCc5 : Cc (-(q ^ 5)) ≠ 0 := by
    unfold Cc
    simpa only [neg_neg, neg_sq, show (q ^ 5) ^ 2 = q ^ 10 by ring] using
      RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 5) (q ^ 10) hq5 hq10
  have hchi5 : thetaChi (-Complex.exp (5 * z)) ≠ 0 := by
    rw [hq5exp, entry251dc_chi_Cc (q ^ 5)]
    exact hCc5
  have hphi5 : thetaPhi (-Complex.exp (5 * z)) ≠ 0 := by
    rw [hq5exp,
      entry251dc_phi_prod (q ^ 5) hq5 (pow_ne_zero 5 hq0)]
    exact mul_ne_zero hBc5 (pow_ne_zero 2 hCc5)
  have hS : ch02S1 z = uc (-q) * vc (-q) ^ 2 := by
    change thetaPhi (-q) / thetaPhi (-Complex.exp (5 * z)) =
      (Bc (-q) / Bc ((-q) ^ 5)) *
        (Cc (-q) / Cc ((-q) ^ 5)) ^ 2
    rw [hq5exp, entry251dc_phi_prod q hq hq0,
      entry251dc_phi_prod (q ^ 5) hq5 (pow_ne_zero 5 hq0), hneg5]
    field_simp [hBc5, hCc5] <;> ring
  have hT : ch02T1 z = r * vc (-q) := by
    change Complex.exp (z / 6) * thetaChi (-q) /
        thetaChi (-Complex.exp (5 * z)) =
      r * (Cc (-q) / Cc ((-q) ^ 5))
    rw [hq5exp, entry251dc_chi_Cc q,
      entry251dc_chi_Cc (q ^ 5), hneg5]
    dsimp [r]
    ring
  have hT6 : ch02T1 z ^ 6 = q * vc (-q) ^ 6 := by
    rw [hT, mul_pow, hr6]
  have hm := mod5_product_complex (-q)
    (by simpa only [norm_neg] using hq) (neg_ne_zero.mpr hq0)
  refine ⟨hchi5, hphi5, ?_⟩
  change ch02S1 z ^ 4 - (1 + ch02T1 z ^ 6) * ch02S1 z ^ 2 +
    5 * ch02T1 z ^ 6 = 0
  rw [hS, hT6]
  calc
    _ = vc (-q) ^ 4 *
        (uc (-q) ^ 4 * vc (-q) ^ 4 - uc (-q) ^ 2 +
          (-q) * uc (-q) ^ 2 * vc (-q) ^ 6 -
            5 * (-q) * vc (-q) ^ 2) := by ring
    _ = 0 := by rw [hm, mul_zero]
