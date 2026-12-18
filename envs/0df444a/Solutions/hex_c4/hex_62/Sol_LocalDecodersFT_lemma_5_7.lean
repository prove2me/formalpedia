-- Prove2me | solution 1 for LocalDecodersFT.lemma_5_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:24:54.291892+00:00
-- url     : https://prove2.me/submissions/49db4f48-971c-4fea-b2f2-23f897127711

import Mathlib
import Definitions.hex_a6.hex_63.Def_LocalDecodersFT_ToricCA
import Theorems.hex_b6.hex_fe.Thm_LocalDecodersFT_lemma_5_4
import Theorems.hex_3f.hex_7e.Thm_LocalDecodersFT_lemma_5_5
import Theorems.hex_9e.hex_44.Thm_LocalDecodersFT_proposition_5_2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open LocalDecodersFT

namespace L57

/-- number of `u ∈ [a, b)` with `u % 3 = 1` -/
def cnt1 (a b : ℕ) : ℕ := ((Finset.Ico a b).filter fun u => u % 3 = 1).card

lemma cnt1_self (a : ℕ) : cnt1 a a = 0 := by simp [cnt1]

lemma cnt1_succ_left (s t : ℕ) (h : s < t) :
    cnt1 s t = cnt1 (s + 1) t + (if s % 3 = 1 then 1 else 0) := by
  unfold cnt1
  rw [← Finset.insert_Ico_add_one_left_eq_Ico h, Finset.filter_insert]
  split_ifs with h1
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

lemma growth_succ_left (s t : ℕ) (h : s < t) :
    toricGrowthOpp s t = toricGrowthOpp (s + 1) t + (if s % 3 ≤ 1 then 1 else 0) := by
  unfold toricGrowthOpp
  rw [← Finset.insert_Ico_add_one_left_eq_Ico h, Finset.filter_insert]
  split_ifs with h1
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

lemma cnt1_le_growth (s t : ℕ) : cnt1 s t ≤ toricGrowthOpp s t := by
  unfold cnt1 toricGrowthOpp
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_filter] at hu ⊢
  exact ⟨hu.1, by omega⟩

lemma cnt1_add (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) : cnt1 a c = cnt1 a b + cnt1 b c := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  induction k generalizing a with
  | zero => simp [cnt1_self]
  | succ k ih =>
    have h1 := ih (a + 1) (by omega) (by omega)
    rw [cnt1_succ_left a c (by omega), cnt1_succ_left a (a + (k + 1)) (by omega),
      show a + 1 + k = a + (k + 1) by omega] at *
    omega

lemma cnt1_one (τ : ℕ) : cnt1 1 τ = (τ + 1) / 3 := by
  induction τ with
  | zero => simp [cnt1]
  | succ n ih =>
    rcases Nat.lt_or_ge n 1 with h | h
    · interval_cases n; simp [cnt1]
    · have h2 : cnt1 1 (n + 1) = cnt1 1 n + cnt1 n (n + 1) := cnt1_add 1 n (n + 1) h (by omega)
      have h3 : cnt1 n (n + 1) = (if n % 3 = 1 then 1 else 0) := by
        rw [cnt1_succ_left n (n + 1) (by omega), cnt1_self]; simp
      rw [h2, h3, ih]
      split_ifs <;> omega

/-- the step relation of a worldline in coordinates -/
def StepOK (x y : ℕ → ℤ) (u : ℕ) : Prop :=
  (x (u + 1) = x u ∧ y (u + 1) = y u) ∨ (x (u + 1) = x u - 1 ∧ y (u + 1) = y u ∧ u % 3 = 0) ∨
    (x (u + 1) = x u ∧ y (u + 1) = y u - 1 ∧ u % 3 = 0)

lemma mono (x y : ℕ → ℤ) (t : ℕ) (hstep : ∀ u, u < t → StepOK x y u) :
    ∀ s, s ≤ t → x t ≤ x s ∧ y t ≤ y s := by
  intro s hs
  obtain ⟨k, rfl⟩ : ∃ k, t = s + k := ⟨t - s, by omega⟩
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    have h1 := ih (s + 1) (fun u hu => hstep u (by omega)) (by omega)
    have h2 := hstep s (by omega)
    rw [show s + 1 + k = s + (k + 1) by omega] at h1
    unfold StepOK at h2
    omega

lemma telescope (x y : ℕ → ℤ) (z1 z2 : ℤ) (τ t : ℕ) (htτ : t ≤ τ)
    (hstep : ∀ u, u < t → StepOK x y u) :
    ∀ s, s ≤ t →
      ((toricGrowthOpp t τ : ℤ) - (z1 - x t).natAbs - (z2 - y t).natAbs) + cnt1 s t +
          2 * (min (x s) z1 - min (x t) z1) + 2 * (min (y s) z2 - min (y t) z2) ≤
        ((toricGrowthOpp s τ : ℤ) - (z1 - x s).natAbs - (z2 - y s).natAbs) := by
  intro s hs
  obtain ⟨k, rfl⟩ : ∃ k, t = s + k := ⟨t - s, by omega⟩
  induction k generalizing s with
  | zero => simp [cnt1_self]
  | succ k ih =>
    have h1 := ih (s + 1) (by omega) (fun u hu => hstep u (by omega)) (by omega)
    rw [show s + 1 + k = s + (k + 1) by omega] at h1
    have h2 := hstep s (by omega)
    have hg := growth_succ_left s τ (by omega)
    have hc := cnt1_succ_left s (s + (k + 1)) (by omega)
    unfold StepOK at h2
    rw [hg, hc]
    split_ifs with g1 g2 g2 <;> omega

lemma pick (V : ℕ → Prop) [DecidablePred V] (t : ℕ) (ht1 : 1 ≤ t) (hVt : V t) :
    ∃ s, 1 ≤ s ∧ s ≤ t ∧ V s ∧ (s = 1 ∨ ¬ V (s - 1)) := by
  have hex : ∃ s, 1 ≤ s ∧ V s := ⟨t, ht1, hVt⟩
  have hs := Nat.find_spec hex
  refine ⟨Nat.find hex, hs.1, Nat.find_min' hex ⟨ht1, hVt⟩, hs.2, ?_⟩
  by_cases h1 : Nat.find hex = 1
  · left; exact h1
  · right; intro hV
    exact Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega) ⟨by omega, hV⟩

lemma step_pred (x y : ℕ → ℤ) (t s : ℕ) (hstep : ∀ u, u < t → StepOK x y u) (hs2 : 2 ≤ s)
    (hst : s ≤ t) : x (s - 1) - 1 ≤ x s ∧ y (s - 1) - 1 ≤ y s := by
  have h := hstep (s - 1) (by omega)
  unfold StepOK at h
  rw [show s - 1 + 1 = s by omega] at h
  omega

lemma cover (x y : ℕ → ℤ) (z1 z2 : ℤ) (τ t : ℕ) (ht1 : 1 ≤ t) (htτ : t ≤ τ)
    (hstep : ∀ u, u < t → StepOK x y u)
    (hhalf : 0 ≤ (z1 - x t) + (z2 - y t))
    (hrad : (z1 - x t).natAbs + (z2 - y t).natAbs ≤ (τ + 1) / 3)
    (V : ℕ → Prop) [DecidablePred V] (hVt : V t)
    (hbind : ∀ s, 2 ≤ s → s ≤ t → ¬ V (s - 1) → z1 ≤ x s ∧ z2 ≤ y s) :
    ∃ s, 1 ≤ s ∧ s ≤ t ∧ V s ∧ (z1 - x s).natAbs + (z2 - y s).natAbs ≤ toricGrowthOpp s τ := by
  obtain ⟨s, hs1, hst, hVs, hor⟩ := pick V t ht1 hVt
  refine ⟨s, hs1, hst, hVs, ?_⟩
  have tel := telescope x y z1 z2 τ t htτ hstep s hst
  have mon := mono x y t hstep s hst
  have hc := cnt1_add 1 t τ ht1 htτ
  have hc1 := cnt1_one τ
  have hle := cnt1_le_growth t τ
  by_cases h1 : s = 1
  · subst h1
    have hc0 : (0 : ℤ) ≤ cnt1 1 t := by positivity
    omega
  · have hs2 : 2 ≤ s := by omega
    have hV' : ¬ V (s - 1) := by
      rcases hor with h | h
      · exact absurd h h1
      · exact h
    obtain ⟨hb1, hb2⟩ := hbind s hs2 hst hV'
    have hc0 : (0 : ℤ) ≤ cnt1 s t := by positivity
    omega

lemma cone_msg (Ex Ey : Finset Z2) (X : ℕ → Z2) (T : ℕ)
    (hX : IsToricWorldline 3 (toricRun 3 (z2Indicator Ex) (z2Indicator Ey)) X T)
    (s τ : ℕ) (hs1 : 1 ≤ s) (hsτ : s ≤ τ) (hτT : τ ≤ T) (ch : Chan) (a b : ℕ)
    (hab : a + b ≤ toricGrowthOpp s τ) :
    (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) τ).m ch
      (X s + ((-1 : ℤ) ^ ch.i * (a : ℤ), (-1 : ℤ) ^ ch.j * (b : ℤ))) = true :=
  lemma_5_5.2 (ToricState.init (z2Indicator Ex) (z2Indicator Ey)) 0 (X s) s τ ch
    (Nat.zero_le _) hsτ
    (fun τ' h1 h2 => lemma_5_4 _ _ X T hX s τ' hs1 h1 (le_trans h2 hτT) ch) τ hsτ le_rfl a b hab

end L57

open L57 in
theorem solution (Ex Ey : Finset Z2) (X : ℕ → Z2) (T : ℕ)
    (hX : IsToricWorldline 3 (toricRun 3 (z2Indicator Ex) (z2Indicator Ey)) X T)
    (t τ : ℕ) (ht1 : 1 ≤ t) (htτ : t ≤ τ) (hτT : τ ≤ T) :
    HalfBallFilled (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) τ) ((τ + 1) / 3) (X t) := by
  classical
  set x : ℕ → ℤ := fun u => (X u).1 with hx
  set y : ℕ → ℤ := fun u => (X u).2 with hy
  have hstep : ∀ u, u < t → StepOK x y u := by
    intro u hu
    have h1 := proposition_5_2 (z2Indicator Ex) (z2Indicator Ey) X T hX u (by omega)
    have h2 : u % 3 ≠ 0 → X (u + 1) = X u := by
      intro h
      rw [(hX.2 u (by omega)).2]
      unfold ToricState.next
      have hl : ¬ (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) u).movesLeft (u % 3) (X u) :=
        fun h' => h h'.2.1
      have hd : ¬ (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) u).movesDown (u % 3) (X u) :=
        fun h' => h h'.2.1
      rw [if_neg hl, if_neg hd]
    unfold StepOK
    rcases h1 with h | h | h
    · left; simp [hx, hy, h]
    · by_cases hu3 : u % 3 = 0
      · refine Or.inr (Or.inl ⟨?_, ?_, hu3⟩) <;> simp [hx, hy, h, xhat]
      · have := h2 hu3
        rw [h] at this
        have h3 := congrArg Prod.fst this
        simp [xhat] at h3
    · by_cases hu3 : u % 3 = 0
      · refine Or.inr (Or.inr ⟨?_, ?_, hu3⟩) <;> simp [hx, hy, h, yhat]
      · have := h2 hu3
        rw [h] at this
        have h3 := congrArg Prod.snd this
        simp [yhat] at h3
  have hmono := mono x y t hstep
  have e1 : ∀ u, (X u).1 = x u := fun _ => rfl
  have e2 : ∀ u, (X u).2 = y u := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨hzd, hzh⟩ := hz
    simp only [z2dist] at hzd
    obtain ⟨s, hs1, hst, hVs, hd⟩ := cover x y z.1 z.2 τ t ht1 htτ hstep (by simp only [hx, hy]; omega)
      (by simp only [hx, hy]; omega) (fun u => ¬ (z.1 < x u ∧ z.2 < y u))
      (by simp only [hx, hy]; omega)
      (fun s hs2 hst hV => by
        have := step_pred x y t s hstep hs2 hst
        simp only [not_not] at hV
        omega)
    by_cases hp : z.1 - x s < 0
    · refine ⟨.c10, ?_⟩
      have hq : 0 ≤ z.2 - y s := by omega
      have := cone_msg Ex Ey X T hX s τ hs1 (le_trans hst htτ) hτT .c10 (x s - z.1).toNat
        (z.2 - y s).toNat (by omega)
      convert this using 2
      ext <;> simp [Chan.i, Chan.j, e1, e2] <;> omega
    · by_cases hq : z.2 - y s < 0
      · refine ⟨.c01, ?_⟩
        have := cone_msg Ex Ey X T hX s τ hs1 (le_trans hst htτ) hτT .c01 (z.1 - x s).toNat
          (y s - z.2).toNat (by omega)
        convert this using 2
        ext <;> simp [Chan.i, Chan.j, e1, e2] <;> omega
      · refine ⟨.c00, ?_⟩
        have := cone_msg Ex Ey X T hX s τ hs1 (le_trans hst htτ) hτT .c00 (z.1 - x s).toNat
          (z.2 - y s).toNat (by omega)
        convert this using 2
        ext <;> simp [Chan.i, Chan.j, e1, e2] <;> omega
  · intro z hz
    obtain ⟨⟨hzd, hzh⟩, hz1⟩ := hz
    have hz1' : z.1 ≤ (X t).1 := hz1
    simp only [z2dist] at hzd
    obtain ⟨s, hs1, hst, hVs, hd⟩ := cover x y z.1 z.2 τ t ht1 htτ hstep (by simp only [hx, hy]; omega)
      (by simp only [hx, hy]; omega) (fun u => y u ≤ z.2)
      (by simp only [hx, hy]; omega)
      (fun s hs2 hst hV => by
        have := step_pred x y t s hstep hs2 hst
        have hm := hmono s hst
        simp only [not_le] at hV
        simp only [hx, hy] at hm this hV ⊢
        omega)
    have hm := hmono s hst
    have hxs : z.1 ≤ x s := by simp only [hx] at hm ⊢; omega
    have := cone_msg Ex Ey X T hX s τ hs1 (le_trans hst htτ) hτT .c10 (x s - z.1).toNat
      (z.2 - y s).toNat (by omega)
    convert this using 2
    ext <;> simp [Chan.i, Chan.j, e1, e2] <;> omega
  · intro z hz
    obtain ⟨⟨hzd, hzh⟩, hz2⟩ := hz
    have hz2' : z.2 ≤ (X t).2 := hz2
    simp only [z2dist] at hzd
    obtain ⟨s, hs1, hst, hVs, hd⟩ := cover x y z.1 z.2 τ t ht1 htτ hstep (by simp only [hx, hy]; omega)
      (by simp only [hx, hy]; omega) (fun u => x u ≤ z.1)
      (by simp only [hx, hy]; omega)
      (fun s hs2 hst hV => by
        have := step_pred x y t s hstep hs2 hst
        have hm := hmono s hst
        simp only [not_le] at hV
        simp only [hx, hy] at hm this hV ⊢
        omega)
    have hm := hmono s hst
    have hys : z.2 ≤ y s := by simp only [hy] at hm ⊢; omega
    have := cone_msg Ex Ey X T hX s τ hs1 (le_trans hst htτ) hτT .c01 (z.1 - x s).toNat
      (y s - z.2).toNat (by omega)
    convert this using 2
    ext <;> simp [Chan.i, Chan.j, e1, e2] <;> omega
