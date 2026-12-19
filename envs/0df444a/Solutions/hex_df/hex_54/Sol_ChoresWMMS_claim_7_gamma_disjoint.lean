-- Prove2me | solution 1 for ChoresWMMS.claim_7_gamma_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:36:11.082729+00:00
-- url     : https://prove2.me/submissions/cd1ed15e-8fb7-49cc-9469-329d2752070d

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace ChoresWMMS.Grp

open Finset

/-- The rank of `orderEmbOfFin s i` in `s` is `i`. -/
theorem rank_orderEmb (s : Finset ℝ) (i : Fin s.card) :
    (s.filter (· < s.orderEmbOfFin rfl i)).card = i := by
  set f := s.orderEmbOfFin rfl
  have : s.filter (· < f i) = (univ.filter (fun j : Fin s.card => j < i)).image f := by
    ext u
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hu, hlt⟩
      have : u ∈ Set.range f := by rw [range_orderEmbOfFin]; exact hu
      obtain ⟨j, rfl⟩ := this
      exact ⟨j, f.lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨orderEmbOfFin_mem s rfl j, f.lt_iff_lt.mpr hj⟩
  rw [this, Finset.card_image_of_injective _ f.injective]
  have : (univ.filter (fun j : Fin s.card => j < i)) = Finset.Iio i := by ext j; simp
  rw [this, Fin.card_Iio]

theorem card_lt_add_card_gt (s : Finset ℝ) (x : ℝ) (hx : x ∈ s) :
    (s.filter (· < x)).card + (s.filter (x < ·)).card + 1 = s.card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := s) (p := (· < x))
  have h2 : s.filter (fun u => ¬ u < x) = insert x (s.filter (x < ·)) := by
    ext u
    simp only [mem_filter, mem_insert, not_lt]
    constructor
    · rintro ⟨hu, hle⟩
      rcases eq_or_lt_of_le hle with h | h
      · left; exact h.symm
      · right; exact ⟨hu, h⟩
    · rintro (rfl | ⟨hu, h⟩)
      · exact ⟨hx, le_rfl⟩
      · exact ⟨hu, h.le⟩
  rw [h2, Finset.card_insert_of_notMem (by simp)] at h1
  omega

variable {n m : ℕ} [NeZero n]

theorem groupOf_le (I : Instance (Fin n) (Fin m)) (a : Fin n) :
    1 ≤ groupOf I a ∧ groupOf I a ≤ numGroups I := by
  unfold groupOf numGroups
  have hx : I.w a ∈ weightValues I := by unfold weightValues; simp
  have := card_lt_add_card_gt (weightValues I) (I.w a) hx
  constructor <;> omega

/-- The weight of an agent's group is her weight. -/
theorem groupWeight_groupOf (I : Instance (Fin n) (Fin m)) (a : Fin n) :
    groupWeight I (groupOf I a) = I.w a := by
  obtain ⟨h1, h2⟩ := groupOf_le I a
  unfold groupWeight
  rw [dif_pos ⟨h1, h2⟩]
  set s := weightValues I
  have hx : I.w a ∈ s := by simp [s, weightValues]
  obtain ⟨i, hi⟩ : ∃ i, s.orderEmbOfFin rfl i = I.w a := by
    have : I.w a ∈ Set.range (s.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hx
    exact this
  have hr := rank_orderEmb s i
  rw [hi] at hr
  have hc := card_lt_add_card_gt s (I.w a) hx
  rw [← hi]
  congr 1
  ext
  simp only [groupOf, numGroups] at *
  show s.card - (1 + (s.filter (fun u => I.w a < u)).card) = i.val
  omega

/-- Agents in a lower-indexed group have a strictly larger weight. -/
theorem w_lt_of_groupOf_lt (I : Instance (Fin n) (Fin m)) (a b : Fin n)
    (h : groupOf I a < groupOf I b) : I.w b < I.w a := by
  by_contra hle
  push Not at hle
  have : groupOf I b ≤ groupOf I a := by
    unfold groupOf
    have : (weightValues I).filter (fun u => I.w b < u) ⊆ (weightValues I).filter (fun u => I.w a < u) := by
      intro u hu; simp only [mem_filter] at hu ⊢; exact ⟨hu.1, lt_of_le_of_lt hle hu.2⟩
    have := Finset.card_le_card this
    omega
  omega

end ChoresWMMS.Grp

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace ChoresWMMS.C1

open Finset

variable {n m : ℕ} [NeZero n]

/-- Every group index `1 ≤ r ≤ k` is the group of some agent. -/
theorem exists_groupOf (I : Instance (Fin n) (Fin m)) (r : ℕ) (hr1 : 1 ≤ r)
    (hrk : r ≤ numGroups I) : ∃ b, groupOf I b = r := by
  set s := weightValues I
  have hk : numGroups I = s.card := rfl
  set idx : Fin s.card := ⟨numGroups I - r, by omega⟩
  set x := s.orderEmbOfFin rfl idx
  have hx : x ∈ s := orderEmbOfFin_mem s rfl _
  obtain ⟨b, -, hb⟩ : ∃ b ∈ (univ : Finset (Fin n)), I.w b = x := by
    simpa [s, weightValues] using hx
  refine ⟨b, ?_⟩
  have hr := Grp.rank_orderEmb s idx
  have hc := Grp.card_lt_add_card_gt s x hx
  unfold groupOf
  rw [hb]
  show 1 + (s.filter (fun u => x < u)).card = r
  have hr' : (s.filter (· < x)).card = numGroups I - r := hr
  have hc' : (s.filter (· < x)).card + (s.filter (x < ·)).card + 1 = numGroups I := hc
  omega

theorem groupOf_lt_iff (I : Instance (Fin n) (Fin m)) (a b : Fin n) :
    groupOf I a < groupOf I b ↔ I.w b < I.w a := by
  constructor
  · exact Grp.w_lt_of_groupOf_lt I a b
  · intro h
    unfold groupOf
    have hsub : (weightValues I).filter (fun u => I.w a < u) ⊂
        (weightValues I).filter (fun u => I.w b < u) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨I.w a, ?_, ?_⟩
        · simp [weightValues, h]
        · simp
      · intro u hu; simp only [mem_filter] at hu ⊢; exact ⟨hu.1, lt_trans h hu.2⟩
    have := Finset.card_lt_card hsub
    omega

end ChoresWMMS.C1

namespace ChoresWMMS.DJ

open Finset

variable {n m : ℕ} [NeZero n]

theorem half_weight (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I) (i : ℕ) (hi : 1 ≤ i)
    (hik : i + 1 ≤ numGroups I) :
    0 < groupWeight I (i + 1) ∧ 2 * groupWeight I (i + 1) ≤ groupWeight I i := by
  obtain ⟨a, ha⟩ := C1.exists_groupOf I i hi (by omega)
  obtain ⟨b, hb⟩ := C1.exists_groupOf I (i + 1) (by omega) hik
  have hga := Grp.groupWeight_groupOf I a
  have hgb := Grp.groupWeight_groupOf I b
  rw [ha] at hga; rw [hb] at hgb
  rw [hga, hgb]
  have hlt : I.w b < I.w a := (C1.groupOf_lt_iff I a b).1 (by omega)
  obtain ⟨hv, -, -, hpow, -⟩ := hI
  have hw0 : 0 < I.w 0 := hv.1 0
  obtain ⟨p, hp⟩ := hpow a
  obtain ⟨q, hq⟩ := hpow b
  refine ⟨hv.1 b, ?_⟩
  rw [hp, hq] at hlt; rw [hp, hq]
  have hpq : p < q := by
    by_contra hc
    push Not at hc
    have : (2 : ℝ) ^ q ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hc
    have : I.w 0 / 2 ^ p ≤ I.w 0 / 2 ^ q :=
      div_le_div_of_nonneg_left hw0.le (by positivity) this
    linarith
  obtain ⟨r, rfl⟩ : ∃ r, q = p + 1 + r := ⟨q - p - 1, by omega⟩
  have h1 : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have e : 2 * (I.w 0 / 2 ^ (p + 1 + r)) = (I.w 0 / 2 ^ p) / 2 ^ r := by
    rw [pow_add, pow_add, pow_one]; field_simp
  rw [e]
  exact div_le_self (by positivity) h1

theorem groupTotal_nonneg (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I) (j : ℕ) :
    0 ≤ groupTotal I j := by
  unfold groupTotal groupWeight
  split_ifs with h
  · apply mul_nonneg (Nat.cast_nonneg _)
    have hx := (weightValues I).orderEmbOfFin_mem rfl
      ⟨numGroups I - j, by have := h.1; have := h.2; simp only [numGroups] at *; omega⟩
    simp only [weightValues, mem_image] at hx
    obtain ⟨b, -, hb⟩ := hx
    exact le_of_lt (lt_of_lt_of_eq (hI.1.1 b) hb)
  · simp

theorem threshold_double (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I) (i : ℕ)
    (hi : 1 ≤ i) (hik : i + 1 ≤ numGroups I) :
    2 * (threshold I i + groupSize I i) ≤ threshold I (i + 1) := by
  obtain ⟨hg'pos, hhalf⟩ := half_weight I hI i hi hik
  have hgpos : 0 < groupWeight I i := by linarith
  unfold threshold
  rw [sum_Ico_succ_top (by omega : 1 ≤ i)]
  set S := ∑ j ∈ Ico 1 i, groupTotal I j
  have hS : 0 ≤ S := sum_nonneg fun j _ => groupTotal_nonneg I hI j
  unfold groupTotal
  set g := groupWeight I i
  set g' := groupWeight I (i + 1)
  set c : ℝ := (groupSize I i : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  rw [le_div_iff₀ hg'pos]
  have e1 : 2 * (S / g + c) * g' = (S + c * g) * (2 * g') / g := by
    field_simp
  rw [e1, div_le_iff₀ hgpos]
  have : 0 ≤ S + c * g := by positivity
  nlinarith

end ChoresWMMS.DJ

open ChoresWMMS ChoresWMMS.DJ Finset in
theorem solution {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (i : ℕ) (hi : 1 ≤ i) (hik : i + 1 ≤ numGroups I) :
    2 * groupWeight I (i + 1) ≤ groupWeight I i ∧
    2 * (threshold I i + groupSize I i) ≤ threshold I (i + 1) ∧
    ∀ h : ℕ, ¬ ((threshold I i + 1 ≤ h ∧ (h : ℝ) ≤ threshold I i + groupSize I i) ∧
      (threshold I (i + 1) + 1 ≤ h ∧ (h : ℝ) ≤ threshold I (i + 1) + groupSize I (i + 1))) := by
  have hd := threshold_double I hI i hi hik
  have hL : 0 ≤ threshold I i := by
    unfold threshold
    apply div_nonneg (sum_nonneg fun j _ => groupTotal_nonneg I hI j)
    have := half_weight I hI i hi hik; linarith
  have hn : (0 : ℝ) ≤ groupSize I i := Nat.cast_nonneg _
  refine ⟨(half_weight I hI i hi hik).2, hd, ?_⟩
  rintro h ⟨⟨_, h2⟩, ⟨h3, _⟩⟩
  linarith
