-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_4_4_2_g
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T03:05:41.364485+00:00
-- url     : https://prove2.me/submissions/dd0058bc-70bc-44f1-a894-25336d3599b4

import Definitions.hex_2c.hex_c9.Def_RamanujanLostNotebook_PartI_ch04_ch04QuadraticLambertTerm
import Definitions.hex_b4.hex_d2.Def_RamanujanLostNotebook_PartI_ch04_ch04LambertTerm
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Theorems.hex_09.hex_6a.Thm_RamanujanLostNotebook_PartI_entry_3_2_2_a
import Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_81.hex_fc.Def_RNotes_PartIII_Chapter04_Entry_4_2_2
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Theorems.hex_22.hex_07.Thm_RamanujanLostNotebook_PartI_entry_3_2_2_b
import Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_81.hex_fc.Def_RNotes_PartIII_Chapter04_Entry_4_2_2
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Theorems.hex_b2.hex_8e.Thm_RamanujanLostNotebook_PartI_entry_4_4_2_c
import Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_81.hex_fc.Def_RNotes_PartIII_Chapter04_Entry_4_2_2
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_e1.hex_9f.Def_RNotes_P2M_PartI_entry_4_4_2_h_aux
import Theorems.hex_69.hex_25.Thm_RamanujanLostNotebook_PartI_entry_4_4_1_a
import Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_81.hex_fc.Def_RNotes_PartIII_Chapter04_Entry_4_2_2
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_4_4_2_g`

Title: Product-weighted G(q)²/H(q) as a Lambert series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.4.2, p. 119, eq. (4.4.13).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology

noncomputable section

/-- Negative-index term of the Lambert series `Lambert(5,1,1)`. -/
lemma e442g_neg_term1 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (k : ℕ) :
    ch04LambertTerm 5 1 1 q (-(k+1)) = -q^3 * (q^(4*k) / (1 - q^(5*k+4))) := by
  have hx : ‖q ^ (5*k+4)‖ < 1 := e442h_norm_pow_lt q hq (by omega)
  have hden : 1 - q ^ (5*k+4) ≠ 0 := e442h_one_sub_ne _ hx
  have hqpow : q ^ (5*k+4) ≠ 0 := pow_ne_zero _ hq0
  unfold ch04LambertTerm
  rw [show (((1:ℕ):ℤ) * (-(k+1) : ℤ)) = -((k+1 : ℕ) : ℤ) by push_cast; ring,
      show (((5:ℕ):ℤ) * (-(k+1) : ℤ) + ((1:ℕ):ℤ)) = -((5*k+4 : ℕ) : ℤ) by push_cast; ring]
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  field_simp [hq0, hden, hqpow]
  have hx : q^(5*k+4) - 1 ≠ 0 := by
    intro h; exact hden (by rw [sub_eq_zero]; exact (sub_eq_zero.mp h).symm)
  rw [div_eq_iff hx]
  ring

/-- The bilateral Lambert sum for `j=1` equals `S1 - q^3 S4`. -/
theorem e442g_B1 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' n : ℤ, ch04LambertTerm 5 1 1 q n) =
      (∑' n : ℕ, ch04QuadraticLambertTerm 1 q (n : ℤ)) -
        q^3 * (∑' n : ℕ, ch04QuadraticLambertTerm 4 q (n : ℤ)) := by
  have hsum : Summable (ch04LambertTerm 5 1 1 q) := (entry_4_4_1_a q hq hq0).2.2.1
  have hsum1 : Summable (fun n : ℕ => ch04LambertTerm 5 1 1 q n) :=
    hsum.comp_injective (fun a b h => Nat.cast_injective h)
  have hsum2 : Summable (fun n : ℕ => ch04LambertTerm 5 1 1 q (-(n+1))) :=
    hsum.comp_injective (fun a b h => by omega)
  rw [tsum_of_nat_of_neg_add_one hsum1 hsum2]
  have hneg : (∑' n : ℕ, ch04LambertTerm 5 1 1 q (-(n+1))) =
      -q^3 * (∑' n : ℕ, ch04QuadraticLambertTerm 4 q (n : ℤ)) := by
    have hcongr : (∑' n : ℕ, ch04LambertTerm 5 1 1 q (-(n+1))) =
        ∑' n : ℕ, -q^3 * (q^(4*n) / (1 - q^(5*n+4))) := by
      exact tsum_congr (fun n => e442g_neg_term1 q hq hq0 n)
    rw [hcongr, tsum_mul_left]
    congr 1
    exact (e442h_lambert q hq 4 (by decide)).tsum_eq
  have hpos : (∑' n : ℕ, ch04LambertTerm 5 1 1 q n) =
      ∑' n : ℕ, ch04QuadraticLambertTerm 1 q (n : ℤ) := by
    have hfun : (fun n : ℕ => ch04LambertTerm 5 1 1 q n) =
        fun n : ℕ => q ^ (1 * n) / (1 - q ^ (5 * n + 1)) := by
      funext n
      simp only [ch04LambertTerm]
      rw [show (((1:ℕ):ℤ) * (n:ℤ)) = ((1*n:ℕ):ℤ) by push_cast; ring,
          show (((5:ℕ):ℤ) * (n:ℤ) + ((1:ℕ):ℤ)) = ((5*n+1:ℕ):ℤ) by push_cast; ring]
      rw [zpow_natCast, zpow_natCast]
    rw [hfun]
    exact (e442h_lambert q hq 1 (by decide)).tsum_eq
  rw [hpos, hneg]
  ring

/-- Negative-index term of the quadratic Lambert series, `j=1`. -/
lemma e442g_neg_quad (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (k : ℕ) :
    ch04QuadraticLambertTerm 1 q (-(k+1)) = -q^3 * ch04QuadraticLambertTerm 4 q (k : ℤ) := by
  have hx : ‖q ^ (5*k+4)‖ < 1 := e442h_norm_pow_lt q hq (by omega)
  have hden : 1 - q ^ (5*k+4) ≠ 0 := e442h_one_sub_ne _ hx
  have hqpow : q ^ (5*k+4) ≠ 0 := pow_ne_zero _ hq0
  unfold ch04QuadraticLambertTerm
  rw [show (5 * (-((k:ℤ) + 1)) ^ 2 + 2 * ((1:ℕ):ℤ) * (-((k:ℤ) + 1))) = ((5*k^2+8*k+3 : ℕ) : ℤ) by push_cast; ring,
      show (5 * (-((k:ℤ) + 1)) + ((1:ℕ):ℤ)) = -((5*k+4 : ℕ) : ℤ) by push_cast; ring,
      show (5 * (k:ℤ) ^ 2 + 2 * ((4:ℕ):ℤ) * (k:ℤ)) = ((5*k^2+8*k : ℕ) : ℤ) by push_cast; ring,
      show (5 * (k:ℤ) + ((4:ℕ):ℤ)) = ((5*k+4 : ℕ) : ℤ) by push_cast; ring]
  simp only [zpow_neg, zpow_natCast]
  rw [show 5*k^2+8*k+3 = (5*k^2+8*k) + 3 by ring, pow_add]
  generalize q ^ (5*k+4) = x at hden hqpow ⊢
  generalize q ^ (5*k^2+8*k) = A
  have hden' : x - 1 ≠ 0 := fun h => hden (by linear_combination -h)
  have key : (1 + x⁻¹) / (1 - x⁻¹) = -((1 + x) / (1 - x)) := by
    rw [← mul_div_mul_left (1 + x⁻¹) (1 - x⁻¹) hqpow, mul_add, mul_sub,
      mul_inv_cancel₀ hqpow, mul_one, ← neg_div, div_eq_div_iff hden' hden]
    ring
  rw [show A * q^3 * (1 + x⁻¹) / (1 - x⁻¹) = A * q^3 * ((1 + x⁻¹) / (1 - x⁻¹)) from
        mul_div_assoc _ _ _, key]
  ring

/-- The bilateral quadratic Lambert sum for `j=1` equals `S1 - q^3 S4`. -/
theorem e442g_bilateral (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    HasSum (ch04QuadraticLambertTerm 1 q)
      ((∑' n : ℕ, ch04QuadraticLambertTerm 1 q (n : ℤ)) -
        q^3 * (∑' n : ℕ, ch04QuadraticLambertTerm 4 q (n : ℤ))) := by
  have hsum1 : Summable (fun n : ℕ => ch04QuadraticLambertTerm 1 q (n : ℤ)) :=
    e442h_quad_summable q hq 1 (by decide)
  have hsum4 : Summable (fun n : ℕ => ch04QuadraticLambertTerm 4 q (n : ℤ)) :=
    e442h_quad_summable q hq 4 (by decide)
  have hcongr : (fun n : ℕ => ch04QuadraticLambertTerm 1 q (-(n+1))) =
      fun n : ℕ => -q^3 * ch04QuadraticLambertTerm 4 q (n : ℤ) := by
    funext n
    exact e442g_neg_quad q hq hq0 n
  have hsum2 : Summable (fun n : ℕ => ch04QuadraticLambertTerm 1 q (-(n+1))) := by
    rw [hcongr]
    exact hsum4.mul_left (-q^3)
  have h := HasSum.of_nat_of_neg_add_one (f := ch04QuadraticLambertTerm 1 q)
    hsum1.hasSum hsum2.hasSum
  have hneg : (∑' n : ℕ, ch04QuadraticLambertTerm 1 q (-(n+1))) =
      -q^3 * (∑' n : ℕ, ch04QuadraticLambertTerm 4 q (n : ℤ)) := by
    rw [hcongr, tsum_mul_left]
  rw [hneg] at h
  convert h using 1
  ring

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    rrG q ≠ 0 ∧ rrH q ≠ 0 ∧
    HasSum (ch04QuadraticLambertTerm 1 q) (eulerF (q ^ 5) ^ 2 * (rrG q ^ 2 / rrH q)) := by
  have hG := entry_3_2_2_a q hq
  have hH := entry_3_2_2_b q hq
  refine ⟨?_, ?_, ?_⟩
  · rw [hG.2.2.2.2.2]
    exact div_ne_zero one_ne_zero hG.2.1
  · rw [hH.2.2.2.2.2]
    exact div_ne_zero one_ne_zero hH.2.1
  have hL := (entry_4_4_2_c q hq hq0).2.2
  have hB1 := e442g_B1 q hq hq0
  have hQ := e442g_bilateral q hq hq0
  rw [← hB1] at hQ
  rw [hL.tsum_eq] at hQ
  exact hQ
