-- Prove2me | solution 1 for ChoresWMMS.claim_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:01:06.904735+00:00
-- url     : https://prove2.me/submissions/aa714366-8286-478f-b230-5c450572027d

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

namespace ChoresWMMS.C3

open Finset

variable {n m : ℕ} [NeZero n]

/-- Before her exit round an agent's cost is below `3 w_a`. -/
theorem cost_lt_of_lt_exit (I : Instance (Fin n) (Fin m)) (own : Fin m → Option (Fin n))
    (a : Fin n) (h : ℕ) (hh : h ≤ m) (hlt : h < exitRound I own a) :
    I.cost a (bundleAfter own h a) < 3 * I.w a := by
  by_contra hge
  push Not at hge
  unfold exitRound at hlt
  simp only at hlt
  split_ifs at hlt with hS
  · have hmem : h ∈ (range (m + 1)).filter
        (fun h => 3 * I.w a ≤ I.cost a (bundleAfter own h a)) := by
      simp only [mem_filter, mem_range]; exact ⟨by omega, hge⟩
    have := Finset.min'_le _ h hmem
    omega
  · exact hS ⟨h, by simp only [mem_filter, mem_range]; exact ⟨by omega, hge⟩⟩

/-- Past `lastAbove a u`, agent `a` pays at most `u`. -/
theorem le_of_gt_lastAbove (I : Instance (Fin n) (Fin m)) (a : Fin n) (u : ℝ) (e : Fin m)
    (he : lastAbove I a u + 1 ≤ e.val + 1) : I.v a e ≤ u := by
  by_contra hlt
  push Not at hlt
  have : e.val + 1 ≤ lastAbove I a u := by
    unfold lastAbove
    exact Finset.le_sup (f := fun e : Fin m => e.val + 1) (by simp [hlt])
  omega

theorem claim_3_main (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own)
    (del : ℕ → Fin n) (hdel : IsLastToExit I own del)
    (i₁ i₂ : ℕ) (h1 : 1 ≤ i₁) (h12 : i₁ < i₂) (h2 : i₂ ≤ numGroups I)
    (e : Fin m) (he₁ : e ∈ lifeWindow I own del i₁) (he₂ : e ∈ lifeWindow I own del i₂)
    (hown : own e = some (del i₁)) :
    2 * I.v (del i₁) e ≤ I.v (del i₂) e := by
  obtain ⟨⟨hw, hv⟩, -, -, hwd, -, hvd, hido, -⟩ := hI
  obtain ⟨hg1, -⟩ := hdel i₁ h1 (by omega)
  obtain ⟨hg2, -⟩ := hdel i₂ (by omega) h2
  -- del i₂ is active at e
  unfold lifeWindow itemInterval at he₂
  simp only [mem_filter, mem_univ, true_and] at he₂
  have hact2 : del i₂ ∈ activeSet I own e := by
    simp only [activeSet, mem_filter, mem_univ, true_and]
    constructor
    · exact cost_lt_of_lt_exit I own (del i₂) e.val (by omega) (by
        unfold exitOfGroup at he₂; omega)
    · have := le_of_gt_lastAbove I (del i₂) (groupWeight I i₂) e (by
        unfold lastExpensive at he₂; omega)
      have hgw := Grp.groupWeight_groupOf I (del i₂)
      rw [hg2] at hgw
      rw [hgw] at this
      exact this
  -- the run's choice
  rcases hrun e with ⟨_, hnone⟩ | ⟨b, hb, hob, hmin, htie⟩
  · rw [hnone] at hown; exact absurd hown (by simp)
  · rw [hob] at hown
    cases hown
    have hle := hmin (del i₂) hact2
    have hwlt : I.w (del i₂) < I.w (del i₁) :=
      Grp.w_lt_of_groupOf_lt I (del i₁) (del i₂) (by rw [hg1, hg2]; exact h12)
    have hstrict : I.v (del i₁) e < I.v (del i₂) e := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · have := htie (del i₂) hact2 heq.symm
        linarith
      · exact hlt
    obtain ⟨p, hp⟩ := hvd (del i₁) e
    obtain ⟨q, hq⟩ := hvd (del i₂) e
    have hω : 0 < I.w 0 := hw 0
    have hqp : q < p := by
      by_contra h
      push Not at h
      have : (2 : ℝ) ^ p ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) h
      rw [hp, hq] at hstrict
      have := (div_lt_div_iff_of_pos_left hω (by positivity) (by positivity)).mp hstrict
      linarith
    rw [hp, hq]
    have : (2 : ℝ) ^ p = 2 ^ (p - q - 1) * 2 * 2 ^ q := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    rw [this]
    have h3 : (1 : ℝ) ≤ 2 ^ (p - q - 1) := one_le_pow₀ (by norm_num)
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < I.w 0 * 2 ^ q := by positivity
    nlinarith

end ChoresWMMS.C3

open ChoresWMMS

theorem solution {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own)
    (del : ℕ → Fin n) (hdel : IsLastToExit I own del)
    (i₁ i₂ : ℕ) (h1 : 1 ≤ i₁) (h12 : i₁ < i₂) (h2 : i₂ ≤ numGroups I)
    (e : Fin m) (he₁ : e ∈ lifeWindow I own del i₁) (he₂ : e ∈ lifeWindow I own del i₂)
    (hown : own e = some (del i₁)) :
    2 * I.v (del i₁) e ≤ I.v (del i₂) e :=
  C3.claim_3_main I hI own hrun del hdel i₁ i₂ h1 h12 h2 e he₁ he₂ hown
