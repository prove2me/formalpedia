-- Prove2me | solution 1 for WernerNondistill.gamma_well_defined
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:17:58.262393+00:00
-- url     : https://prove2.me/submissions/7a1fa10e-8b61-4a0b-b68c-573d798ef149

import Mathlib
import Definitions.hex_bf.hex_6b.Def_WernerNondistill_Gamma

open WernerNondistill

private lemma power_increment {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2)
    (n : ℕ) : y ^ (n + 1) - x ^ (n + 1) ≤ y - x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb : y ^ (n + 1) ≤ 1 / 2 :=
      (pow_le_of_le_one (hx.trans hxy) (by linarith) (Nat.succ_ne_zero n)).trans hy
    have hd := sub_nonneg.mpr hxy
    rw [pow_succ y (n + 1), pow_succ x (n + 1)]
    linarith only [mul_le_mul_of_nonneg_right hb hd, mul_le_mul_of_nonneg_left ih hx,
      mul_le_mul_of_nonneg_right (hxy.trans hy) hd]

private lemma sum_increment {s : Finset ℕ} {i : ℕ} (hi : i ∈ s)
    (f g : ℕ → ℝ) (h : ∀ j ∈ s, f j ≤ g j) :
    g i - f i ≤ (∑ j ∈ s, g j) - ∑ j ∈ s, f j := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.single_le_sum (f := fun j => g j - f j)
    (fun j hj => sub_nonneg.mpr (h j hj)) hi

private lemma poly_drop {k : ℕ} (hk : 3 ≤ k) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1 / 2) : pPoly k y ≤ pPoly k x - 2 * (y - x) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hlin := mul_le_mul_of_nonneg_right hk' (sub_nonneg.mpr hxy)
  unfold pPoly
  by_cases ho : Odd k
  · rw [if_pos ho, if_pos ho]
    have h0 : 0 ∈ Finset.range (k / 2) := Finset.mem_range.mpr (by omega)
    have hs := sum_increment h0
      (fun l => (k.choose (2 * l + 1) : ℝ) * x ^ (2 * l + 1))
      (fun l => (k.choose (2 * l + 1) : ℝ) * y ^ (2 * l + 1))
      (by intro l _; gcongr)
    simp only [mul_zero, zero_add, Nat.choose_one_right, pow_one] at hs
    linarith only [hs, hlin, hxy]
  · rw [if_neg ho, if_neg ho]
    have hk4 : 4 ≤ k := by
      by_contra! h
      have : k = 3 := by omega
      exact ho (this ▸ (show Odd 3 from ⟨1, rfl⟩))
    have h1 : 1 ∈ (Finset.Ico 1 (k / 2)).filter Odd :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ⟨0, rfl⟩⟩
    have hs := sum_increment h1
      (fun j => (k.choose j : ℝ) * (2 * x ^ j + x ^ (k - j)))
      (fun j => (k.choose j : ℝ) * (2 * y ^ j + y ^ (k - j)))
      (by intro j _; gcongr)
    simp only [Nat.choose_one_right, pow_one] at hs
    have ht : (k : ℝ) * x ^ (k - 1) ≤ (k : ℝ) * y ^ (k - 1) := by gcongr
    have hm : (if Odd (k / 2) then (3 / 2 : ℝ) * k.choose (k / 2) * x ^ (k / 2) else 0)
        ≤ (if Odd (k / 2) then (3 / 2 : ℝ) * k.choose (k / 2) * y ^ (k / 2) else 0) := by
      split <;> gcongr
    have hp := power_increment hx hxy hy (k - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hp
    linarith only [hs, ht, hm, hp, hlin, hxy]

private lemma poly_zero {k : ℕ} (hk : 3 ≤ k) : pPoly k 0 = 1 := by
  unfold pPoly
  split
  · simp
  · have hs : (∑ j ∈ (Finset.Ico 1 (k / 2)).filter Odd,
        (k.choose j : ℝ) * (2 * (0 : ℝ) ^ j + 0 ^ (k - j))) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hb := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
      simp [zero_pow (by omega : j ≠ 0), zero_pow (by omega : k - j ≠ 0)]
    rw [hs]
    simp [zero_pow (by omega : k ≠ 0), zero_pow (by omega : k / 2 ≠ 0)]

private lemma poly_root (k : ℕ) (hk : 2 ≤ k) :
    ∃! a : ℝ, a ∈ Set.Ioc 0 (1 / 2) ∧ pPoly k a = 0 := by
  rcases hk.eq_or_lt with rfl | hk
  · refine ⟨1 / 2, ⟨⟨by norm_num, le_rfl⟩, ?_⟩, ?_⟩
    · norm_num [pPoly, Nat.odd_iff]
    · rintro a ⟨⟨_, ha⟩, hz⟩
      norm_num [pPoly, Nat.odd_iff] at hz
      nlinarith [sq_nonneg (a - 1 / 2)]
  · have hc : Continuous (fun x => pPoly k x) := by
      unfold pPoly
      split_ifs <;> fun_prop
    have h0 := poly_zero hk
    have hhalf := poly_drop hk (x := 0) (y := 1 / 2) le_rfl (by norm_num) le_rfl
    have hz : (0 : ℝ) ∈ Set.Ico (pPoly k (1 / 2)) (pPoly k 0) := by
      constructor <;> linarith
    obtain ⟨a, ha, hpa⟩ := intermediate_value_Ioc' (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hc.continuousOn hz
    refine ⟨a, ⟨ha, hpa⟩, ?_⟩
    rintro b ⟨hb, hpb⟩
    rcases le_total a b with hab | hba
    · linarith only [poly_drop hk ha.1.le hab hb.2, hpa, hpb, hab]
    · linarith only [poly_drop hk hb.1.le hba ha.2, hpa, hpb, hba]

theorem solution (k : ℕ) (hk : 2 ≤ k) :
    (∃! a : ℝ, a ∈ Set.Ioc 0 (1 / 2) ∧ pPoly k a = 0) ∧
      gamma k ∈ Set.Ioc 0 (1 / 2) ∧ pPoly k (gamma k) = 0 := by
  have hu := poly_root k hk
  refine ⟨hu, ?_⟩
  obtain ⟨a, ha, huniq⟩ := hu
  have hs : {b : ℝ | b ∈ Set.Ioc 0 (1 / 2) ∧ pPoly k b = 0} = {a} := by
    ext b
    exact ⟨huniq b, fun h => (Set.mem_singleton_iff.mp h).symm ▸ ha⟩
  rw [gamma, hs, csSup_singleton]
  exact ha
