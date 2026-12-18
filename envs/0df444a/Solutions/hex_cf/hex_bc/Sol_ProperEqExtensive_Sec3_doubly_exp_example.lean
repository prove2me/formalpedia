-- Prove2me | solution 1 for ProperEqExtensive.Sec3.doubly_exp_example
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:44:05.009307+00:00
-- url     : https://prove2.me/submissions/310370f5-35ba-49e4-930e-f2b25ffbf938

import Definitions.hex_86.hex_42.Def_ProperEqExtensive_Hard

namespace ProperEqExtensive.Sec3

open Finset

theorem dxe_chain {κ : Type} [Fintype κ] (V : Finset (κ → ℝ)) (f : (κ → ℝ) → ℝ)
    (hf : Set.InjOn f V) (w : (κ → ℝ) → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hw : ∀ s ∈ V, ∀ s' ∈ V, f s < f s' → w s ≤ ε * w s') (t : κ → ℝ) (ht : t ∈ V)
    (htop : ∀ s ∈ V, f s ≤ f t) :
    ∀ n : ℕ, ∀ s ∈ V, (V.filter (fun s' => f s < f s')).card = n → w s ≤ ε ^ n * w t := by
  intro n
  induction n with
  | zero =>
    intro s hs hc
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc
    have h1 : f s = f t := le_antisymm (htop s hs) (not_lt.mp (hc ht))
    rw [hf hs ht h1]; simp
  | succ n ih =>
    intro s hs hc
    have hne : (V.filter (fun s' => f s < f s')).Nonempty := by
      rw [← Finset.card_pos, hc]; omega
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image _ f hne
    rw [Finset.mem_filter] at hm
    have hB : V.filter (fun s' => f m < f s') = (V.filter (fun s' => f s < f s')).erase m := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hy, hlt⟩
        exact ⟨fun h => by rw [h] at hlt; exact lt_irrefl _ hlt, hy, lt_trans hm.2 hlt⟩
      · rintro ⟨hne, hy, hlt⟩
        refine ⟨hy, lt_of_le_of_ne (hmin y (Finset.mem_filter.mpr ⟨hy, hlt⟩)) ?_⟩
        intro h; exact hne (hf hy hm.1 h.symm)
    have hcm : (V.filter (fun s' => f m < f s')).card = n := by
      rw [hB, Finset.card_erase_of_mem (Finset.mem_filter.mpr hm), hc]; rfl
    have h1 := hw s hs m hm.1 hm.2
    have h2 := ih m hm.1 hcm
    calc w s ≤ ε * w m := h1
      _ ≤ ε * (ε ^ n * w t) := mul_le_mul_of_nonneg_left h2 hε
      _ = ε ^ (n + 1) * w t := by ring

theorem dxe_card_inj {κ : Type} [Fintype κ] (V : Finset (κ → ℝ)) (f : (κ → ℝ) → ℝ)
    (hf : Set.InjOn f V) :
    Set.InjOn (fun s => (V.filter (fun s' => f s < f s')).card) V := by
  have key : ∀ a ∈ V, ∀ b ∈ V, f a < f b →
      (V.filter (fun s' => f b < f s')).card < (V.filter (fun s' => f a < f s')).card := by
    intro a ha b hb hab
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨b, Finset.mem_filter.mpr ⟨hb, hab⟩, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, lt_trans hab hy.2⟩
  intro a ha b hb hc
  by_contra hne
  have hfne : f a ≠ f b := fun h => hne (hf ha hb h)
  rcases lt_or_gt_of_ne hfne with h | h
  · have := key a ha b hb h; simp only at hc; omega
  · have := key b hb a ha h; simp only at hc; omega

def gN (n : ℕ) (b : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, 2 ^ (i : ℕ) * (if b i then 1 else 0)

theorem gN_succ (n : ℕ) (b : Fin (n + 1) → Bool) :
    gN (n + 1) b = (if b 0 then 1 else 0) + 2 * gN n (Fin.tail b) := by
  unfold gN
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, Fin.tail]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  split_ifs with h <;> simp [h, mul_comm]

theorem gN_lt (n : ℕ) (b : Fin n → Bool) : gN n b < 2 ^ n := by
  induction n with
  | zero => simp [gN]
  | succ n ih =>
    rw [gN_succ, pow_succ]
    have := ih (Fin.tail b)
    split_ifs <;> omega

theorem gN_inj (n : ℕ) : Function.Injective (gN n) := by
  induction n with
  | zero => intro a b _; funext i; exact i.elim0
  | succ n ih =>
    intro a b h
    rw [gN_succ, gN_succ] at h
    have h0 : a 0 = b 0 := by
      cases ha : a 0 <;> cases hb : b 0 <;> simp [ha, hb] at h ⊢ <;> omega
    have ht : gN n (Fin.tail a) = gN n (Fin.tail b) := by
      rw [h0] at h; omega
    have := ih ht
    funext i
    refine Fin.cases h0 (fun j => ?_) i
    exact congrFun this j

theorem gN_last (n : ℕ) (b : Fin (n + 1) → Bool) :
    gN (n + 1) b = gN n (fun i => b (Fin.castSucc i)) + 2 ^ n * (if b (Fin.last n) then 1 else 0) := by
  unfold gN
  rw [Fin.sum_univ_castSucc]
  simp

theorem ip_hcVec (n : ℕ) (b : Fin n → Bool) :
    ip (fun i : Fin n => -(2 : ℝ) ^ (i : ℕ)) (hcVec b) = -((gN n b : ℕ) : ℝ) := by
  unfold ip hcVec gN
  push_cast
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

theorem hcVec_inj (n : ℕ) : Function.Injective (fun b : Fin n → Bool => hcVec b) := by
  intro a b h
  funext i
  have := congrFun h i
  simp only [hcVec] at this
  cases ha : a i <;> cases hb : b i <;> simp_all

theorem dxe_geom (M : ℕ) (S : Finset ℕ) (hS : ∀ j ∈ S, M ≤ j) :
    ∑ j ∈ S, ((1 : ℝ) / 2) ^ j ≤ 2 * ((1 : ℝ) / 2) ^ M := by
  obtain ⟨K, hK⟩ : ∃ K, ∀ j ∈ S, j < K := ⟨S.sup id + 1, fun j hj =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)⟩
  have hsub : S ⊆ Finset.Ico M (max K M) := by
    intro j hj; rw [Finset.mem_Ico]; exact ⟨hS j hj, lt_of_lt_of_le (hK j hj) (le_max_left _ _)⟩
  calc ∑ j ∈ S, ((1 : ℝ) / 2) ^ j ≤ ∑ j ∈ Finset.Ico M (max K M), ((1 : ℝ) / 2) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (((1 : ℝ) / 2) ^ (max K M) - ((1 : ℝ) / 2) ^ M) / ((1 : ℝ) / 2 - 1) :=
        geom_sum_Ico (by norm_num) (le_max_right _ _)
    _ ≤ 2 * ((1 : ℝ) / 2) ^ M := by
        have : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (max K M) := by positivity
        rw [div_le_iff_of_neg (by norm_num)]; nlinarith

theorem dxe_main (d : ℕ) (x : Fin (d + 1) → ℝ)
    (hx : IsEpsProperBRVert (Finset.univ.image (fun b : Fin (d + 1) → Bool => hcVec b))
      (fun i => -(2 : ℝ) ^ (i : ℕ)) (1 / 2) x) :
    0 < x (Fin.last d) ∧ x (Fin.last d) ≤ (2 : ℝ) ^ d / (2 : ℝ) ^ (2 ^ d) := by
  obtain ⟨w, hwpos, hwsum, hxeq, hw⟩ := hx
  set V := Finset.univ.image (fun b : Fin (d + 1) → Bool => hcVec b) with hV
  set u : Fin (d + 1) → ℝ := fun i => -(2 : ℝ) ^ (i : ℕ) with hu
  set f : (Fin (d + 1) → ℝ) → ℝ := fun s => ip u s with hfdef
  have hfV : ∀ b, f (hcVec b) = -((gN (d + 1) b : ℕ) : ℝ) := fun b => ip_hcVec (d + 1) b
  have hfinj : Set.InjOn f V := by
    intro s hs s' hs' h
    simp only [hV, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hs hs'
    obtain ⟨b, rfl⟩ := hs; obtain ⟨b', rfl⟩ := hs'
    rw [hfV, hfV] at h
    have : gN (d + 1) b = gN (d + 1) b' := by exact_mod_cast neg_inj.mp h
    rw [gN_inj _ this]
  set t := hcVec (fun _ : Fin (d + 1) => false) with htdef
  have htV : t ∈ V := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hgt : gN (d + 1) (fun _ => false) = 0 := by simp [gN]
  have htop : ∀ s ∈ V, f s ≤ f t := by
    intro s hs
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hs
    rw [hfV, hfV, hgt]; simp
  have hchain := dxe_chain V f hfinj w (1 / 2) (by norm_num) hw t htV htop
  set cB : (Fin (d + 1) → ℝ) → ℕ := fun s => (V.filter (fun s' => f s < f s')).card with hcB
  have hcBinj : Set.InjOn cB V := dxe_card_inj V f hfinj
  set A1 := V.filter (fun s => s (Fin.last d) = 1) with hA1
  have hval : ∀ s ∈ V, s (Fin.last d) = 0 ∨ s (Fin.last d) = 1 := by
    intro s hs
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hs
    simp only [hcVec]; split_ifs <;> simp
  have hxl : x (Fin.last d) = ∑ s ∈ A1, w s := by
    rw [hxeq, Finset.sum_apply, hA1, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s hs
    rcases hval s hs with h | h <;> simp [h]
  have hM : ∀ s ∈ A1, 2 ^ d ≤ cB s := by
    intro s hs
    rw [hA1, Finset.mem_filter] at hs
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hs.1
    have hbl : b (Fin.last d) = true := by
      have := hs.2; simp only [hcVec] at this; split_ifs at this with h
      · exact h
      · norm_num at this
    let emb : (Fin d → Bool) → (Fin (d + 1) → ℝ) := fun c => hcVec (Fin.snoc c false : Fin (d + 1) → Bool)
    have hembinj : Function.Injective emb := by
      intro c c' h
      have h1 := hcVec_inj (d + 1) h
      have := congrArg Fin.init h1
      simpa [Fin.init_snoc] using this
    have hsub : Finset.univ.image emb ⊆ V.filter (fun s' => f (hcVec b) < f s') := by
      intro y hy
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      show f (hcVec b) < f (hcVec (Fin.snoc c false : Fin (d + 1) → Bool))
      rw [hfV, hfV, gN_last, gN_last]
      simp only [Fin.snoc_last, hbl]
      have h1 := gN_lt d (fun i => (Fin.snoc c false : Fin (d + 1) → Bool) (Fin.castSucc i))
      have h2 : gN d (fun i => (Fin.snoc c false : Fin (d + 1) → Bool) (Fin.castSucc i)) +
          2 ^ d * (if false = true then 1 else 0) <
          gN d (fun i => b (Fin.castSucc i)) + 2 ^ d * (if true = true then 1 else 0) := by
        simp only [if_true, mul_one, Bool.false_eq_true, if_false, mul_zero, add_zero]; omega
      exact neg_lt_neg (by exact_mod_cast h2)
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hembinj] at this
    simpa using this
  have hbound : ∀ s ∈ A1, w s ≤ (1 / 2 : ℝ) ^ (cB s) * w t := by
    intro s hs
    exact hchain (cB s) s (Finset.mem_filter.mp hs).1 rfl
  have hA1V : A1 ⊆ V := Finset.filter_subset _ _
  have hsumA : ∑ s ∈ A1, w s ≤ 2 * (1 / 2 : ℝ) ^ (2 ^ d) * w t := by
    calc ∑ s ∈ A1, w s ≤ ∑ s ∈ A1, (1 / 2 : ℝ) ^ (cB s) * w t := Finset.sum_le_sum hbound
      _ = (∑ j ∈ A1.image cB, (1 / 2 : ℝ) ^ j) * w t := by
          rw [Finset.sum_mul, Finset.sum_image]
          intro a ha b hb h; exact hcBinj (hA1V ha) (hA1V hb) h
      _ ≤ (2 * (1 / 2 : ℝ) ^ (2 ^ d)) * w t := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt (hwpos t htV))
          apply dxe_geom (2 ^ d)
          intro j hj
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hj
          exact hM s hs
  have htA1 : t ∉ A1 := by
    intro h; rw [hA1, Finset.mem_filter] at h; have := h.2; simp [htdef, hcVec] at this
  have hwt : ∑ s ∈ A1, w s + w t ≤ 1 := by
    rw [← hwsum, add_comm, ← Finset.sum_insert htA1]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro y hy; rw [Finset.mem_insert] at hy; rcases hy with rfl | hy
      · exact htV
      · exact hA1V hy
    · intro i hi _; exact le_of_lt (hwpos i hi)
  have hone : hcVec (fun _ : Fin (d + 1) => true) ∈ A1 := by
    rw [hA1, Finset.mem_filter]
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), by simp [hcVec]⟩
  refine ⟨?_, ?_⟩
  · rw [hxl]
    exact Finset.sum_pos (fun i hi => hwpos i (hA1V hi)) ⟨_, hone⟩
  · rw [hxl]
    set X := ∑ s ∈ A1, w s
    set q := (1 / 2 : ℝ) ^ (2 ^ d) with hq
    have hq' : (2 : ℝ) ^ d / (2 : ℝ) ^ (2 ^ d) = 2 ^ d * q := by
      rw [hq, div_eq_mul_inv, one_div, inv_pow]
    rw [hq']
    have hqpos : 0 < q := by positivity
    have hX0 : 0 ≤ X := Finset.sum_nonneg (fun i hi => le_of_lt (hwpos i (hA1V hi)))
    have hwt0 : 0 < w t := hwpos t htV
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have : q = 1 / 2 := by rw [hq]; norm_num
      rw [this] at hsumA ⊢
      norm_num at hsumA ⊢; linarith
    · have h2d : (2 : ℝ) ≤ 2 ^ d := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
      have : X ≤ 2 * q := by
        have hwt1 : w t ≤ 1 := by linarith
        nlinarith
      nlinarith

end ProperEqExtensive.Sec3

theorem solution (d : ℕ) (x : Fin (d + 1) → ℝ)
    (hx : ProperEqExtensive.IsEpsProperBRVert (Finset.univ.image (fun b : Fin (d + 1) → Bool => ProperEqExtensive.hcVec b))
      (fun i => -(2 : ℝ) ^ (i : ℕ)) (1 / 2) x) :
    0 < x (Fin.last d) ∧ x (Fin.last d) ≤ (2 : ℝ) ^ d / (2 : ℝ) ^ (2 ^ d) :=
  ProperEqExtensive.Sec3.dxe_main d x hx
