-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_4_4_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:22:32.52698+00:00
-- url     : https://prove2.me/submissions/8c9e9e8a-e752-414a-8959-83bb91228497

import Definitions.hex_b4.hex_d2.Def_RamanujanLostNotebook_PartI_ch04_ch04LambertTerm
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_81.hex_fc.Def_RNotes_PartIII_Chapter04_Entry_4_2_2
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_55.hex_e8.Def_RNotes_PartII_Chapter03_RamanujanOnePsiOne
import Definitions.hex_6b.hex_fb.Def_RNotes_PartII_Chapter04_Entry_4_3_1_Finite
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_4_4_2`

Title: Bilateral Lambert product evaluation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Lemma 4.4.2, p. 118, eq. (4.4.4).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open RNotes
open Filter
open scoped Topology BigOperators

noncomputable section

private lemma hqpow_ne_one (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (m : ℤ)
    (hm : ¬ (5:ℤ) ∣ m) : q ^ m ≠ 1 := by
  intro h
  have hnorm : ‖q ^ m‖ = 1 := by rw [h]; simp
  rw [norm_zpow] at hnorm
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  rcases lt_trichotomy m 0 with hlt | h0 | hgt
  · have : 1 < ‖q‖ ^ m := one_lt_zpow_of_neg₀ hqpos hq hlt
    linarith
  · subst h0
    exact hm ⟨0, by ring⟩
  · have : ‖q‖ ^ m < 1 := zpow_lt_one₀ hqpos hq hgt
    linarith

private lemma qpow_ne_one_of_pos (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (m : ℤ)
    (hm : 0 < m) : q ^ m ≠ 1 := by
  intro h
  have hnorm : ‖q ^ m‖ = 1 := by rw [h]; simp
  rw [norm_zpow] at hnorm
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have : ‖q‖ ^ m < 1 := zpow_lt_one₀ hqpos hq hm
  linarith

private lemma qpow_ne_one_of_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (m : ℤ)
    (hm : m ≠ 0) : q ^ m ≠ 1 := by
  intro h
  have hnorm : ‖q ^ m‖ = 1 := by rw [h]; simp
  rw [norm_zpow] at hnorm
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  rcases lt_trichotomy m 0 with hlt | h0 | hgt
  · have : 1 < ‖q‖ ^ m := one_lt_zpow_of_neg₀ hqpos hq hlt
    linarith
  · exact hm h0
  · have : ‖q‖ ^ m < 1 := zpow_lt_one₀ hqpos hq hgt
    linarith

private lemma prod_zpow_range (q : ℂ) (hq0 : q ≠ 0) (f : ℕ → ℤ) (m : ℕ) :
    (∏ l ∈ Finset.range m, q ^ f l) = q ^ (∑ l ∈ Finset.range m, f l) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, ih, Finset.sum_range_succ, ← zpow_add₀ hq0]

private lemma q5_zpow (q : ℂ) (k : ℤ) : (q ^ 5) ^ k = q ^ (5 * k) := by
  rw [show q ^ 5 = q ^ ((5 : ℤ)) from (zpow_natCast q 5).symm]
  exact (zpow_mul q 5 k).symm

private lemma fac_eq (q : ℂ) (hq0 : q ≠ 0) (a : ℤ) (m n : ℕ) :
    q ^ a * (q ^ 5) ^ (-(m : ℤ)) * (q ^ 5) ^ n = q ^ (a - 5 * (m : ℤ) + 5 * (n : ℤ)) := by
  rw [← zpow_natCast (q ^ 5) n, q5_zpow, q5_zpow, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
  congr 1
  ring

private lemma finQ_F4_ne (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (j0 m : ℕ)
    (hj0 : 0 < j0) (hj5 : j0 < 5) :
    Upstream.finiteQPoch (q ^ ((5 : ℤ) - (j0 : ℤ)) * (q ^ 5) ^ (-(m : ℤ))) (q ^ 5) m ≠ 0 := by
  apply RNotes.finiteQPoch_ne_zero_of_factors
  intro n
  rw [RNotes.qPochhammerFactor, fac_eq q hq0]
  apply sub_ne_zero.mpr
  apply Ne.symm
  apply qpow_ne_one_of_ne_zero q hq hq0
  omega

private lemma ratio_algebra (E PA PB PC PD PI PJ F1 F2 F3 F4 c : ℂ)
    (hF1 : F1 ≠ 0) (hF3 : F3 ≠ 0) (hF4 : F4 ≠ 0) (hC : PC ≠ 0) (hD : PD ≠ 0)
    (hI : PI ≠ 0) (hJ : PJ ≠ 0) (hr : F2 * F3 = c * (F1 * F4)) :
    (E ^ 2 * (PA / F1) * (F2 * PB)) / ((PC / F3) * (F4 * PD) * PI * PJ) =
      c * ((E ^ 2 * PA * PB) / (PC * PD * PI * PJ)) := by
  have hF2 : F2 = c * (F1 * F4) / F3 := by rw [eq_div_iff hF3, hr]
  rw [hF2]
  field_simp <;> ring

private lemma qPochInf_shift_pos (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ) (m : ℕ)
    (hfin : Upstream.finiteQPoch a q m ≠ 0) :
    qPochInf (a * q ^ m) q = qPochInf a q / Upstream.finiteQPoch a q m := by
  have h := RNotes.qPochhammerInfinity_eq_finite_mul_shift a q hq m
  rw [eq_div_iff hfin]
  exact (mul_comm _ _).trans h.symm

private lemma qPochInf_shift_neg (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (a : ℂ) (m : ℕ) :
    qPochInf (a * q ^ (-(m : ℤ))) q =
      Upstream.finiteQPoch (a * q ^ (-(m : ℤ))) q m * qPochInf a q := by
  have h := RNotes.qPochhammerInfinity_eq_finite_mul_shift (a * q ^ (-(m : ℤ))) q hq m
  have hshift : (a * q ^ (-(m : ℤ))) * q ^ m = a := by
    rw [mul_assoc, ← zpow_natCast q m, ← zpow_add₀ hq0]
    simp
  rw [hshift] at h
  exact h

private lemma finite_ratio_prod (q : ℂ) (hq0 : q ≠ 0) (i j0 m : ℕ) :
    (∏ l ∈ Finset.range m, (1 - q ^ ((5 : ℤ) - (i : ℤ) - (j0 : ℤ) - 5 * (m : ℤ) + 5 * (l : ℤ)))) *
    (∏ l ∈ Finset.range m, (1 - q ^ ((j0 : ℤ) + 5 * (l : ℤ)))) =
    q ^ (-(i : ℤ) * (m : ℤ)) *
    (∏ l ∈ Finset.range m, (1 - q ^ ((i : ℤ) + (j0 : ℤ) + 5 * (l : ℤ)))) *
    (∏ l ∈ Finset.range m, (1 - q ^ ((5 : ℤ) - (j0 : ℤ) - 5 * (m : ℤ) + 5 * (l : ℤ)))) := by
  let s : ℕ → ℤ := fun l => (5 : ℤ) - (i : ℤ) - (j0 : ℤ) - 5 * (m : ℤ) + 5 * (l : ℤ)
  let t : ℕ → ℤ := fun l => (5 : ℤ) - (j0 : ℤ) - 5 * (m : ℤ) + 5 * (l : ℤ)
  let u : ℕ → ℤ := fun l => (i : ℤ) + (j0 : ℤ) + 5 * (l : ℤ)
  let v : ℕ → ℤ := fun l => (j0 : ℤ) + 5 * (l : ℤ)
  have hF2 : (∏ l ∈ Finset.range m, (1 - q ^ s l)) =
      (-1)^m * q ^ (∑ l ∈ Finset.range m, s l) * (∏ l ∈ Finset.range m, (1 - q ^ u l)) := by
    have hcongr : (∏ l ∈ Finset.range m, (1 - q ^ s l)) =
        ∏ l ∈ Finset.range m, ((-q ^ s l) * (1 - q ^ (-s l))) := by
      apply Finset.prod_congr rfl
      intro l hl
      have h : q ^ s l * q ^ (-s l) = 1 := by rw [← zpow_add₀ hq0]; simp
      rw [show -q ^ s l * (1 - q ^ (-s l)) = 1 - q ^ s l by
        rw [neg_mul, mul_sub, mul_one, h]; ring]
    rw [hcongr, Finset.prod_mul_distrib]
    congr 1
    · rw [show (∏ l ∈ Finset.range m, (-q ^ s l)) =
          ∏ l ∈ Finset.range m, ((-1 : ℂ) * q ^ s l) by
        apply Finset.prod_congr rfl; intro l hl; ring]
      rw [Finset.prod_mul_distrib]
      congr 1
      · simp
      · exact prod_zpow_range q hq0 s m
    · have hneg : ∀ l ∈ Finset.range m, -s l = u (m - 1 - l) := by
        intro l hl
        have hl' : l < m := Finset.mem_range.mp hl
        simp [s, u]
        omega
      calc
        (∏ l ∈ Finset.range m, (1 - q ^ (-s l))) =
            ∏ l ∈ Finset.range m, (1 - q ^ (u (m - 1 - l))) := by
          apply Finset.prod_congr rfl
          intro l hl
          rw [hneg l hl]
        _ = ∏ l ∈ Finset.range m, (1 - q ^ u l) := by
          simpa using Finset.prod_range_reflect (fun l => (1 - q ^ u l)) m
  have hF4 : (∏ l ∈ Finset.range m, (1 - q ^ t l)) =
      (-1)^m * q ^ (∑ l ∈ Finset.range m, t l) * (∏ l ∈ Finset.range m, (1 - q ^ v l)) := by
    have hcongr : (∏ l ∈ Finset.range m, (1 - q ^ t l)) =
        ∏ l ∈ Finset.range m, ((-q ^ t l) * (1 - q ^ (-t l))) := by
      apply Finset.prod_congr rfl
      intro l hl
      have h : q ^ t l * q ^ (-t l) = 1 := by rw [← zpow_add₀ hq0]; simp
      rw [show -q ^ t l * (1 - q ^ (-t l)) = 1 - q ^ t l by
        rw [neg_mul, mul_sub, mul_one, h]; ring]
    rw [hcongr, Finset.prod_mul_distrib]
    congr 1
    · rw [show (∏ l ∈ Finset.range m, (-q ^ t l)) =
          ∏ l ∈ Finset.range m, ((-1 : ℂ) * q ^ t l) by
        apply Finset.prod_congr rfl; intro l hl; ring]
      rw [Finset.prod_mul_distrib]
      congr 1
      · simp
      · exact prod_zpow_range q hq0 t m
    · have hneg : ∀ l ∈ Finset.range m, -t l = v (m - 1 - l) := by
        intro l hl
        have hl' : l < m := Finset.mem_range.mp hl
        simp [t, v]
        omega
      calc
        (∏ l ∈ Finset.range m, (1 - q ^ (-t l))) =
            ∏ l ∈ Finset.range m, (1 - q ^ (v (m - 1 - l))) := by
          apply Finset.prod_congr rfl
          intro l hl
          rw [hneg l hl]
        _ = ∏ l ∈ Finset.range m, (1 - q ^ v l) := by
          simpa using Finset.prod_range_reflect (fun l => (1 - q ^ v l)) m
  have hsum : (∑ l ∈ Finset.range m, s l) =
      (∑ l ∈ Finset.range m, t l) + (-(i : ℤ) * (m : ℤ)) := by
    have h : ∀ l ∈ Finset.range m, s l = t l + (-(i : ℤ)) := by
      intro l hl
      simp [s, t]
      ring
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
    simp
    ring
  change (∏ l ∈ Finset.range m, (1 - q ^ s l)) * (∏ l ∈ Finset.range m, (1 - q ^ v l)) =
    q ^ (-(i : ℤ) * (m : ℤ)) * (∏ l ∈ Finset.range m, (1 - q ^ u l)) *
      (∏ l ∈ Finset.range m, (1 - q ^ t l))
  rw [hF2, hF4, hsum, zpow_add₀ hq0]
  ring

private lemma finite_ratio (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (i j0 m : ℕ) (hi0 : 0 < i) (hj0pos : 0 < j0) (hj0 : j0 < 5) :
    (Upstream.finiteQPoch (q ^ ((5 : ℤ) - (i : ℤ) - (j0 : ℤ)) * (q ^ 5) ^ (-(m : ℤ))) (q ^ 5) m *
      Upstream.finiteQPoch (q ^ (j0 : ℤ)) (q ^ 5) m) /
    (Upstream.finiteQPoch (q ^ ((i : ℤ) + (j0 : ℤ))) (q ^ 5) m *
      Upstream.finiteQPoch (q ^ ((5 : ℤ) - (j0 : ℤ)) * (q ^ 5) ^ (-(m : ℤ))) (q ^ 5) m) =
    q ^ (-(i : ℤ) * (m : ℤ)) := by
  have hF1 : Upstream.finiteQPoch (q ^ ((i : ℤ) + (j0 : ℤ))) (q ^ 5) m =
      ∏ l ∈ Finset.range m, (1 - q ^ ((i : ℤ) + (j0 : ℤ) + 5 * (l : ℤ))) := by
    rw [RNotes.finiteQPoch_eq_prod_range]
    apply Finset.prod_congr rfl
    intro l hl
    congr 1
    have h1 : (q ^ 5) ^ l = q ^ ((5 : ℤ) * (l : ℤ)) := by
      rw [← zpow_natCast (q ^ 5) l]
      rw [show q ^ 5 = q ^ ((5 : ℤ)) from (zpow_natCast q 5).symm]
      rw [← zpow_mul]
    rw [h1, ← zpow_add₀ hq0]
  have hF2 : Upstream.finiteQPoch (q ^ ((5 : ℤ) - (i : ℤ) - (j0 : ℤ)) * (q ^ 5) ^ (-(m : ℤ))) (q ^ 5) m =
      ∏ l ∈ Finset.range m, (1 - q ^ ((5 : ℤ) - (i : ℤ) - (j0 : ℤ) - 5 * (m : ℤ) + 5 * (l : ℤ))) := by
    rw [RNotes.finiteQPoch_eq_prod_range]
    apply Finset.prod_congr rfl
    intro l hl
    rw [fac_eq q hq0]
  have hF3 : Upstream.finiteQPoch (q ^ (j0 : ℤ)) (q ^ 5) m =
      ∏ l ∈ Finset.range m, (1 - q ^ ((j0 : ℤ) + 5 * (l : ℤ))) := by
    rw [RNotes.finiteQPoch_eq_prod_range]
    apply Finset.prod_congr rfl
    intro l hl
    congr 1
    have h1 : (q ^ 5) ^ l = q ^ ((5 : ℤ) * (l : ℤ)) := by
      rw [← zpow_natCast (q ^ 5) l]
      rw [show q ^ 5 = q ^ ((5 : ℤ)) from (zpow_natCast q 5).symm]
      rw [← zpow_mul]
    rw [h1, ← zpow_add₀ hq0]
  have hF4 : Upstream.finiteQPoch (q ^ ((5 : ℤ) - (j0 : ℤ)) * (q ^ 5) ^ (-(m : ℤ))) (q ^ 5) m =
      ∏ l ∈ Finset.range m, (1 - q ^ ((5 : ℤ) - (j0 : ℤ) - 5 * (m : ℤ) + 5 * (l : ℤ))) := by
    rw [RNotes.finiteQPoch_eq_prod_range]
    apply Finset.prod_congr rfl
    intro l hl
    rw [fac_eq q hq0]
  have hF1ne : Upstream.finiteQPoch (q ^ ((i : ℤ) + (j0 : ℤ))) (q ^ 5) m ≠ 0 := by
    apply RNotes.finiteQPoch_ne_zero_of_norm_lt_one
    · have hz : q ^ ((i : ℤ) + (j0 : ℤ)) = q ^ (i + j0) := by
        rw [show (i : ℤ) + (j0 : ℤ) = ((i + j0 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      rw [hz, norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (Nat.ne_of_gt (by omega : 0 < i + j0))
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hF4ne : Upstream.finiteQPoch (q ^ ((5 : ℤ) - (j0 : ℤ)) * (q ^ 5) ^ (-(m : ℤ))) (q ^ 5) m ≠ 0 :=
    finQ_F4_ne q hq hq0 j0 m hj0pos hj0
  have h := finite_ratio_prod q hq0 i j0 m
  rw [← hF1, ← hF2, ← hF3, ← hF4] at h
  rw [div_eq_iff (mul_ne_zero hF1ne hF4ne)]
  rw [mul_assoc] at h
  exact h

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes
open Filter
open scoped Topology BigOperators
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (i j : ℕ) (hi0 : 0 < i) (hi5 : i < 5) (hj : j % 5 ≠ 0) :
    (∀ n : ℤ, 1 - q ^ (5 * n + (j : ℤ)) ≠ 0) ∧
    (qPochInf (q ^ j) (q ^ 5) * qPochInf (q ^ ((5 : ℤ) - (j : ℤ))) (q ^ 5) * qPochInf (q ^ i) (q ^ 5) * qPochInf (q ^ (5 - i)) (q ^ 5)) ≠ 0 ∧
    HasSum (ch04LambertTerm 5 i j q)
      ((eulerF (q ^ 5) ^ 2 * qPochInf (q ^ (i + j)) (q ^ 5) * qPochInf (q ^ ((5 : ℤ) - (i : ℤ) - (j : ℤ))) (q ^ 5)) / (qPochInf (q ^ j) (q ^ 5) * qPochInf (q ^ ((5 : ℤ) - (j : ℤ))) (q ^ 5) * qPochInf (q ^ i) (q ^ 5) * qPochInf (q ^ (5 - i)) (q ^ 5))) := by
  have ha : ∀ n : ℤ, 1 - q ^ (5 * n + (j : ℤ)) ≠ 0 := by
    intro n
    apply sub_ne_zero.mpr
    apply Ne.symm
    apply hqpow_ne_one q hq hq0
    intro hdvd
    have hdvd_j : (5:ℤ) ∣ (j:ℤ) := by
      have : (5:ℤ) ∣ (5 * n + (j:ℤ)) - 5 * n := dvd_sub hdvd (dvd_mul_right 5 n)
      simpa using this
    exact hj (Nat.dvd_iff_mod_eq_zero.mp (Int.natCast_dvd_natCast.mp hdvd_j))
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hqPoch (k : ℤ) (hk : ¬ (5:ℤ) ∣ k) : qPochInf (q ^ k) (q ^ 5) ≠ 0 := by
    change RNotes.qPochhammerInfinity (q ^ k) (q ^ 5) ≠ 0
    apply RNotes.qPochhammerInfinity_ne_zero
    · exact hq5
    · intro n
      rw [RNotes.qPochhammerFactor]
      have hfac : q ^ k * (q ^ 5) ^ n = q ^ (k + 5 * (n : ℤ)) := by
        rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hq0]
        congr 1
      rw [hfac]
      apply sub_ne_zero.mpr
      apply Ne.symm
      apply hqpow_ne_one q hq hq0
      intro hdvd
      apply hk
      have : (5:ℤ) ∣ (k + 5 * (n:ℤ)) - 5 * (n:ℤ) := dvd_sub hdvd (dvd_mul_right 5 (n:ℤ))
      simpa using this
  have h5j : ¬ (5:ℤ) ∣ (j:ℤ) := by
    intro h
    exact hj (Nat.dvd_iff_mod_eq_zero.mp (Int.natCast_dvd_natCast.mp h))
  have h5_5j : ¬ (5:ℤ) ∣ ((5:ℤ) - (j:ℤ)) := by
    intro h
    apply h5j
    have : (5:ℤ) ∣ ((5:ℤ) - (j:ℤ)) + 5 := dvd_add h (dvd_refl 5)
    simpa using this
  have h5i : ¬ (5:ℤ) ∣ (i:ℤ) := by
    intro h
    have hnat : 5 ∣ i := Int.natCast_dvd_natCast.mp h
    have hmod : i % 5 = 0 := Nat.dvd_iff_mod_eq_zero.mp hnat
    have : i % 5 = i := Nat.mod_eq_of_lt hi5
    omega
  have h5_5i : ¬ (5:ℤ) ∣ ((5 - i : ℕ) : ℤ) := by
    intro h
    have hnat : 5 ∣ (5 - i) := Int.natCast_dvd_natCast.mp h
    have hmod : (5 - i) % 5 = 0 := Nat.dvd_iff_mod_eq_zero.mp hnat
    have hlt : 5 - i < 5 := by omega
    have : (5 - i) % 5 = 5 - i := Nat.mod_eq_of_lt hlt
    omega
  have hb1 : qPochInf (q ^ j) (q ^ 5) ≠ 0 := by
    have h := hqPoch (j:ℤ) h5j
    rwa [zpow_natCast] at h
  have hb2 : qPochInf (q ^ ((5 : ℤ) - (j : ℤ))) (q ^ 5) ≠ 0 := hqPoch _ h5_5j
  have hb3 : qPochInf (q ^ i) (q ^ 5) ≠ 0 := by
    have h := hqPoch (i:ℤ) h5i
    rwa [zpow_natCast] at h
  have hb4 : qPochInf (q ^ (5 - i)) (q ^ 5) ≠ 0 := by
    have h := hqPoch ((5 - i : ℕ) : ℤ) h5_5i
    rwa [zpow_natCast] at h
  have hb : (qPochInf (q ^ j) (q ^ 5) * qPochInf (q ^ ((5 : ℤ) - (j : ℤ))) (q ^ 5) * qPochInf (q ^ i) (q ^ 5) * qPochInf (q ^ (5 - i)) (q ^ 5)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hb1 hb2) hb3) hb4
  let R : ℕ → ℕ → ℂ := fun i j =>
    (eulerF (q ^ 5) ^ 2 * qPochInf (q ^ (i + j)) (q ^ 5) * qPochInf (q ^ ((5 : ℤ) - (i : ℤ) - (j : ℤ))) (q ^ 5)) /
      (qPochInf (q ^ j) (q ^ 5) * qPochInf (q ^ ((5 : ℤ) - (j : ℤ))) (q ^ 5) * qPochInf (q ^ i) (q ^ 5) * qPochInf (q ^ (5 - i)) (q ^ 5))
  have hbase : HasSum (ch04LambertTerm 5 i (j % 5) q) (R i (j % 5)) := by
    have hj0pos : 0 < j % 5 := Nat.pos_of_ne_zero hj
    have hj0lt : j % 5 < 5 := Nat.mod_lt _ (by norm_num)
    have h5j0 : ¬ (5:ℤ) ∣ ((j % 5 : ℕ) : ℤ) := by
      intro h
      have hnat : 5 ∣ j % 5 := Int.natCast_dvd_natCast.mp h
      have hmod : (j % 5) % 5 = 0 := Nat.dvd_iff_mod_eq_zero.mp hnat
      rw [Nat.mod_eq_of_lt hj0lt] at hmod
      exact h5j (Int.natCast_dvd_natCast.mpr (Nat.dvd_iff_mod_eq_zero.mpr hmod))
    have hb1j0 : qPochInf (q ^ (j % 5)) (q ^ 5) ≠ 0 := by
      have h := hqPoch ((j % 5 : ℕ) : ℤ) h5j0
      rwa [zpow_natCast] at h
    have h5_5j0 : ¬ (5:ℤ) ∣ ((5:ℤ) - ((j % 5 : ℕ) : ℤ)) := by
      intro h
      apply h5j0
      have : (5:ℤ) ∣ ((5:ℤ) - ((j % 5 : ℕ) : ℤ)) + 5 := dvd_add h (dvd_refl 5)
      simpa using this
    have hb2j0 : qPochInf (q ^ ((5 : ℤ) - ((j % 5 : ℕ) : ℤ))) (q ^ 5) ≠ 0 := hqPoch _ h5_5j0
    have hpow_lt (k : ℕ) (hk : 0 < k) : ‖q ^ k‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (Nat.ne_of_gt hk)
    have e6 : q ^ 5 / q ^ (j % 5) = q ^ (5 - j % 5) := by
      rw [div_eq_iff (pow_ne_zero _ hq0), ← pow_add]
      congr 1
      omega
    have e6z : q ^ 5 / q ^ (j % 5) = q ^ ((5 : ℤ) - ((j % 5 : ℕ) : ℤ)) := by
      rw [div_eq_iff (pow_ne_zero _ hq0)]
      rw [show q ^ 5 = q ^ ((5 : ℕ) : ℤ) from (zpow_natCast q 5).symm]
      rw [show q ^ (j % 5) = q ^ ((j % 5 : ℕ) : ℤ) from (zpow_natCast q (j % 5)).symm]
      rw [← zpow_add₀ hq0]
      congr 1
      omega
    have e7 : q ^ 5 / q ^ i = q ^ (5 - i) := by
      rw [div_eq_iff (pow_ne_zero _ hq0), ← pow_add]
      congr 1
      omega
    have hK := RNotes.PartIII.Chapter04.Entry_4_2_2.kronecker_hasSum
      (q ^ (j % 5)) (q ^ 5) (q ^ i)
      (pow_ne_zero _ hq0) (pow_ne_zero _ hq0) hq5
      (by rw [show q ^ (j % 5) * q ^ 5 = q ^ (j % 5 + 5) by ring]; exact hpow_lt _ (by omega))
      (by rw [e6]; exact hpow_lt _ (by omega))
      (pow_ne_zero _ hq0) (hpow_lt i hi0)
      (by rw [e7]; exact hpow_lt _ (by omega))
      (hqpow_ne_one q hq hq0 ((j % 5 : ℕ) : ℤ) h5j0)
    have hden : 1 - q ^ (j % 5) ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (hqpow_ne_one q hq hq0 ((j % 5 : ℕ) : ℤ) h5j0))
    have hP5 : qPochInf (q ^ 5) (q ^ 5) = eulerF (q ^ 5) := by rfl
    have hshift : qPochInf (q ^ (j % 5 + 5)) (q ^ 5) = qPochInf (q ^ (j % 5)) (q ^ 5) / (1 - q ^ (j % 5)) := by
      change RNotes.qPochhammerInfinity (q ^ (j % 5 + 5)) (q ^ 5) =
        RNotes.qPochhammerInfinity (q ^ (j % 5)) (q ^ 5) / (1 - q ^ (j % 5))
      have h := RNotes.qPochhammerInfinity_eq_finite_mul_shift (q ^ (j % 5)) (q ^ 5) hq5 1
      rw [show q ^ (j % 5) * (q ^ 5) ^ 1 = q ^ (j % 5 + 5) by ring] at h
      rw [show Upstream.finiteQPoch (q ^ (j % 5)) (q ^ 5) 1 = 1 - q ^ (j % 5) by
        rw [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_zero]; ring] at h
      rw [h]
      field_simp [hden]
    have hv : RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue
        (q ^ (j % 5)) (q ^ (j % 5) * q ^ 5) (q ^ 5) (q ^ i) =
        (1 - q ^ (j % 5)) * R i (j % 5) := by
      unfold RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue
      have hqPI : ∀ a q : ℂ, RNotes.qPochhammerInfinity a q = qPochInf a q := fun a q => rfl
      simp only [hqPI]
      have e1 : q ^ (j % 5) * q ^ 5 / q ^ (j % 5) = q ^ 5 := by field_simp [hq0]
      have e2 : q ^ 5 / (q ^ (j % 5) * q ^ i) = q ^ ((5 : ℤ) - (i : ℤ) - ((j % 5 : ℕ) : ℤ)) := by
        rw [div_eq_iff (mul_ne_zero (pow_ne_zero _ hq0) (pow_ne_zero _ hq0))]
        have h5 : q ^ 5 = q ^ ((5 : ℕ) : ℤ) := (zpow_natCast q 5).symm
        have hj5 : q ^ (j % 5) = q ^ ((j % 5 : ℕ) : ℤ) := (zpow_natCast q (j % 5)).symm
        have hi : q ^ i = q ^ ((i : ℕ) : ℤ) := (zpow_natCast q i).symm
        rw [h5, hj5, hi, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
        congr 1
        ring_nf
      have e3 : q ^ (j % 5) * q ^ 5 / (q ^ (j % 5) * q ^ i) = q ^ (5 - i) := by
        rw [mul_div_mul_left (q ^ 5) (q ^ i) (pow_ne_zero _ hq0)]
        exact e7
      have e4 : q ^ (j % 5) * q ^ i = q ^ (i + j % 5) := by
        rw [← pow_add]; congr 1; omega
      have e5 : q ^ (j % 5) * q ^ 5 = q ^ (j % 5 + 5) := by
        rw [← pow_add]
      rw [e1, e2, e3, e6z, e4, e5]
      rw [hP5, hshift]
      unfold R
      field_simp [hb1j0, hb2j0, hb3, hb4, hden]
    rw [hv] at hK
    have hterm : ∀ n : ℤ, (1 - q ^ (j % 5)) / (1 - q ^ (j % 5) * (q ^ 5) ^ n) * (q ^ i) ^ n =
        (1 - q ^ (j % 5)) * ch04LambertTerm 5 i (j % 5) q n := by
      intro n
      unfold ch04LambertTerm
      have hfac : q ^ (j % 5) * (q ^ 5) ^ n = q ^ (5 * n + ((j % 5 : ℕ) : ℤ)) := by
        have h1 : (q ^ 5) ^ n = q ^ ((5 : ℤ) * n) := by
          have h5 : q ^ 5 = q ^ ((5 : ℕ) : ℤ) := (zpow_natCast q 5).symm
          rw [h5, ← zpow_mul]
          norm_num
        have h2 : q ^ (j % 5) = q ^ ((j % 5 : ℕ) : ℤ) := by
          rw [zpow_natCast]
        rw [h1, h2, ← zpow_add₀ hq0]
        congr 1
        ring
      have hnum : (q ^ i) ^ n = q ^ ((i : ℤ) * n) := by
        rw [← zpow_natCast, ← zpow_mul]
      rw [hfac, hnum]
      ring_nf
    rw [show (fun n : ℤ => (1 - q ^ (j % 5)) / (1 - q ^ (j % 5) * (q ^ 5) ^ n) * (q ^ i) ^ n) =
        (fun n : ℤ => (1 - q ^ (j % 5)) * ch04LambertTerm 5 i (j % 5) q n) by
      funext n; exact hterm n] at hK
    have h := hK.mul_left (1 - q ^ (j % 5))⁻¹
    have hcw (w : ℂ) : (1 - q ^ (j % 5))⁻¹ * ((1 - q ^ (j % 5)) * w) = w := by
      rw [← mul_assoc, inv_mul_cancel₀ hden, one_mul]
    rw [hcw (R i (j % 5))] at h
    refine h.congr_fun ?_
    intro n
    exact (hcw _).symm
  have hc : HasSum (ch04LambertTerm 5 i j q)
      ((eulerF (q ^ 5) ^ 2 * qPochInf (q ^ (i + j)) (q ^ 5) * qPochInf (q ^ ((5 : ℤ) - (i : ℤ) - (j : ℤ))) (q ^ 5)) / (qPochInf (q ^ j) (q ^ 5) * qPochInf (q ^ ((5 : ℤ) - (j : ℤ))) (q ^ 5) * qPochInf (q ^ i) (q ^ 5) * qPochInf (q ^ (5 - i)) (q ^ 5))) := by
    let j0 : ℕ := j % 5
    let m : ℕ := j / 5
    have hj0pos : 0 < j0 := by simp [j0]; exact Nat.pos_of_ne_zero hj
    have hj0lt : j0 < 5 := by simpa [j0] using Nat.mod_lt j (by norm_num : 0 < 5)
    have hj_eq : j = j0 + 5 * m := by
      simp [j0, m, Nat.mod_add_div]
    have hjz : (j : ℤ) = (j0 : ℤ) + 5 * (m : ℤ) := by
      have h := Nat.mod_add_div j 5
      simp [j0, m]
      omega
    have hterm (n : ℤ) : ch04LambertTerm 5 i j q n =
        q ^ (-(i : ℤ) * (m : ℤ)) * ch04LambertTerm 5 i j0 q (n + (m : ℤ)) := by
      unfold ch04LambertTerm
      rw [hjz]
      have hden : (5 : ℤ) * n + ((j0 : ℤ) + 5 * (m : ℤ)) = 5 * (n + (m : ℤ)) + (j0 : ℤ) := by ring
      push_cast
      rw [hden]
      have hnum : q ^ ((i : ℤ) * n) = q ^ (-(i : ℤ) * (m : ℤ)) * q ^ ((i : ℤ) * (n + (m : ℤ))) := by
        rw [← zpow_add₀ hq0]
        congr 1
        ring
      rw [hnum]
      ring
    have hreindex : HasSum (fun n : ℤ => q ^ (-(i : ℤ) * (m : ℤ)) * ch04LambertTerm 5 i j0 q (n + (m : ℤ)))
        (q ^ (-(i : ℤ) * (m : ℤ)) * R i j0) := by
      have h := (Equiv.addRight (m : ℤ)).hasSum_iff.mpr (hbase.mul_left (q ^ (-(i : ℤ) * (m : ℤ))))
      simp only [Function.comp_def, Equiv.coe_addRight] at h
      exact h
    have hR : R i j = q ^ (-(i : ℤ) * (m : ℤ)) * R i j0 := by
      let A : ℂ := q ^ (i + j0)
      let B : ℂ := q ^ ((5 : ℤ) - (i : ℤ) - (j0 : ℤ))
      let C : ℂ := q ^ j0
      let D : ℂ := q ^ ((5 : ℤ) - (j0 : ℤ))
      let F1 : ℂ := Upstream.finiteQPoch A (q^5) m
      let F2 : ℂ := Upstream.finiteQPoch (B * (q^5)^(-(m:ℤ))) (q^5) m
      let F3 : ℂ := Upstream.finiteQPoch C (q^5) m
      let F4 : ℂ := Upstream.finiteQPoch (D * (q^5)^(-(m:ℤ))) (q^5) m
      have hq50 : q^5 ≠ 0 := pow_ne_zero 5 hq0
      have hA : q ^ (i + j) = A * (q^5)^m := by
        simp only [A]; rw [← pow_mul, ← pow_add, add_assoc, ← hj_eq]
      have hB : q ^ ((5 : ℤ) - (i : ℤ) - (j : ℤ)) = B * (q^5)^(-(m:ℤ)) := by
        simp only [B]; rw [q5_zpow, ← zpow_add₀ hq0]; congr 1; omega
      have hC : q ^ j = C * (q^5)^m := by
        simp only [C]; rw [← pow_mul, ← pow_add, ← hj_eq]
      have hD : q ^ ((5 : ℤ) - (j : ℤ)) = D * (q^5)^(-(m:ℤ)) := by
        simp only [D]; rw [q5_zpow, ← zpow_add₀ hq0]; congr 1; omega
      have hfin1 : F1 ≠ 0 := by
        simp only [F1, A]
        apply RNotes.finiteQPoch_ne_zero_of_norm_lt_one
        · rw [norm_pow]
          exact pow_lt_one₀ (norm_nonneg q) hq (Nat.ne_of_gt (by omega : 0 < i + j0))
        · exact hq5
      have hfin3 : F3 ≠ 0 := by
        simp only [F3, C]
        apply RNotes.finiteQPoch_ne_zero_of_norm_lt_one
        · rw [norm_pow]
          exact pow_lt_one₀ (norm_nonneg q) hq (Nat.ne_of_gt hj0pos)
        · exact hq5
      have hpA : qPochInf (q^(i+j)) (q^5) = qPochInf A (q^5) / F1 := by
        rw [hA]
        exact qPochInf_shift_pos (q^5) hq5 A m hfin1
      have hpB : qPochInf (q^((5:ℤ)-(i:ℤ)-(j:ℤ))) (q^5) = F2 * qPochInf B (q^5) := by
        rw [hB]
        exact qPochInf_shift_neg (q^5) hq5 hq50 B m
      have hpC : qPochInf (q^j) (q^5) = qPochInf C (q^5) / F3 := by
        rw [hC]
        exact qPochInf_shift_pos (q^5) hq5 C m hfin3
      have hpD : qPochInf (q^((5:ℤ)-(j:ℤ))) (q^5) = F4 * qPochInf D (q^5) := by
        rw [hD]
        exact qPochInf_shift_neg (q^5) hq5 hq50 D m
      have hpC0 : qPochInf C (q^5) ≠ 0 := by
        have h := hqPoch (j0 : ℤ) (by
          intro h; have h' := Int.natCast_dvd_natCast.mp h; omega)
        rwa [zpow_natCast] at h
      have hpD0 : qPochInf D (q^5) ≠ 0 :=
        hqPoch _ (by intro h; omega)
      have hF4ne : F4 ≠ 0 := finQ_F4_ne q hq hq0 j0 m hj0pos hj0lt
      have hratio : F2 * F3 = q ^ (-(i:ℤ) * (m:ℤ)) * (F1 * F4) := by
        have h := finite_ratio q hq hq0 i j0 m hi0 hj0pos hj0lt
        rw [show (i:ℤ) + (j0:ℤ) = ((i + j0 : ℕ) : ℤ) by push_cast; ring] at h
        simp only [zpow_natCast] at h
        exact (div_eq_iff (mul_ne_zero hfin1 hF4ne)).mp h
      have hRj : R i j = (eulerF (q^5)^2 * (qPochInf A (q^5) / F1) * (F2 * qPochInf B (q^5))) /
          ((qPochInf C (q^5) / F3) * (F4 * qPochInf D (q^5)) * qPochInf (q^i) (q^5) * qPochInf (q^(5-i)) (q^5)) := by
        unfold R
        rw [hpA, hpB, hpC, hpD]
      have hRj0 : R i j0 = (eulerF (q^5)^2 * qPochInf A (q^5) * qPochInf B (q^5)) /
          (qPochInf C (q^5) * qPochInf D (q^5) * qPochInf (q^i) (q^5) * qPochInf (q^(5-i)) (q^5)) := by
        unfold R
        simp only [A, B, C, D]
      rw [hRj, hRj0]
      exact ratio_algebra _ _ _ _ _ _ _ F1 F2 F3 F4 _ hfin1 hfin3 hF4ne hpC0 hpD0 hb3 hb4 hratio
    have hsum : HasSum (fun n : ℤ => q ^ (-(i : ℤ) * (m : ℤ)) * ch04LambertTerm 5 i j0 q (n + (m : ℤ))) (R i j) := by
      rw [hR]
      exact hreindex
    refine hsum.congr_fun ?_
    intro n
    exact hterm n
  exact ⟨ha, hb, hc⟩
