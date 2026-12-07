-- Prove2me | solution 1 for FriedgutCoalition.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:31:56.74793+00:00
-- url     : https://prove2.me/submissions/bbae3f32-3792-4cba-8155-fa96f1ec5ee0

import Mathlib
import Definitions.hex_18.hex_c5.Def_FriedgutCoalition_maxSel

open FriedgutCoalition

namespace FCL43

theorem maxSel_lt_iff {ℓ r : ℕ} [NeZero r] (a : Fin ℓ → Fin r) (ha : Monotone a) (j : ℕ)
    (hj : 1 ≤ j) (y : Fin ℓ → Bool) :
    (maxSel a y).val < j ↔ ∀ k, j ≤ (a k).val → y k = false := by
  unfold maxSel
  split_ifs with h
  · constructor
    · intro hlt k hk
      by_contra hyk
      have hk' : k ∈ Finset.univ.filter (fun k => y k = true) := by simpa using hyk
      have h2 : (a k).val ≤ (a ((Finset.univ.filter fun k => y k = true).max' h)).val :=
        ha (Finset.le_max' _ k hk')
      omega
    · intro H
      have hm := Finset.max'_mem _ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      by_contra hc
      have := H ((Finset.univ.filter fun k => y k = true).max' h) (by omega)
      rw [this] at hm
      exact absurd hm (by simp)
  · constructor
    · intro _ k _
      by_contra hyk
      exact h ⟨k, by simpa using hyk⟩
    · intro _
      simp only [Fin.val_zero]
      omega

theorem wProb_allFalse {ℓ : ℕ} (p : ℝ) (T : Finset (Fin ℓ)) :
    wProb (bern p) (fun y : Fin ℓ → Bool => ∀ k ∈ T, y k = false) = (1 - p) ^ T.card := by
  classical
  unfold wProb
  have h1 : ∀ y : Fin ℓ → Bool, (if (∀ k ∈ T, y k = false) then ∏ i, bern p (y i) else 0)
      = ∏ i, (if i ∈ T ∧ y i = true then 0 else bern p (y i)) := by
    intro y
    split_ifs with hy
    · refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [if_neg]
      rintro ⟨hi, hyi⟩
      simp [hy i hi] at hyi
    · push Not at hy
      obtain ⟨k, hk, hyk⟩ := hy
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ k)
      simp [hk, hyk]
  convert (show (∑ y : Fin ℓ → Bool, ∏ i, (if i ∈ T ∧ y i = true then (0:ℝ) else bern p (y i)))
      = (1 - p) ^ T.card from ?_) using 2 with y
  · convert h1 y
  rw [← Fintype.prod_sum (fun i b => if i ∈ T ∧ b = true then (0:ℝ) else bern p b)]
  have h2 : ∀ i : Fin ℓ, ∑ b : Bool, (if i ∈ T ∧ b = true then (0:ℝ) else bern p b)
      = if i ∈ T then 1 - p else 1 := by
    intro i
    by_cases hi : i ∈ T <;> simp [hi, bern]
  simp_rw [h2]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

theorem wProb_split {ℓ r : ℕ} (σ : Bool → ℝ) (f : (Fin ℓ → Bool) → Fin r) (i : ℕ) :
    wProb σ (fun y => (f y).val < i + 1) =
      wProb σ (fun y => (f y).val = i) + wProb σ (fun y => (f y).val < i) := by
  classical
  unfold wProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  dsimp only
  split_ifs <;> first | ring1 | (exfalso; omega)

theorem exists_thr (q x : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ∃ d : ℕ, ∀ m : ℕ, (x ≤ q ^ m ↔ m ≤ d) := by
  classical
  have hex : ∃ m, q ^ (m + 1) < x := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 hq1
    exact ⟨n, lt_of_le_of_lt (pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_succ n)) hn⟩
  refine ⟨Nat.find hex, fun m => ?_⟩
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h1 := Nat.find_spec hex
    have : q ^ (k + 1) ≤ q ^ (Nat.find hex + 1) :=
      pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    linarith
  · intro h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using hx1
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have := Nat.find_min hex (show k < Nat.find hex by omega)
      push Not at this
      exact this

theorem card_ge {ℓ : ℕ} (t : ℕ) :
    (Finset.univ.filter fun k : Fin ℓ => t ≤ k.val).card = ℓ - t := by
  have : (Finset.univ.filter fun k : Fin ℓ => t ≤ k.val).map Fin.valEmbedding = Finset.Ico t ℓ := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_Ico]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨hk, k.isLt⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← Finset.card_map, this, Nat.card_Ico]

end FCL43

open FCL43 in
theorem solution {r : ℕ} [NeZero r] (p : ℝ) (hp0 : 0 < p) (hp : p < 1 / 2) :
    ∃ (ℓ : ℕ) (a : Fin ℓ → Fin r), Monotone a ∧
      ∀ i : Fin r, |selLaw p a i - 1 / (r : ℝ)| ≤ 2 * p := by
  classical
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hr : (0:ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have hthr : ∀ i : ℕ, ∃ d : ℕ, 1 ≤ i → i ≤ r → ∀ m : ℕ, ((i:ℝ) / r ≤ (1 - p) ^ m ↔ m ≤ d) := by
    intro i
    by_cases hi : 1 ≤ i ∧ i ≤ r
    · have hi0 : (0:ℝ) < i := by exact_mod_cast hi.1
      have hir : (i:ℝ) ≤ r := by exact_mod_cast hi.2
      obtain ⟨d, hd⟩ := exists_thr (1 - p) (i / r) hq0 hq1 (by positivity)
        ((div_le_one hr).mpr hir)
      exact ⟨d, fun _ _ => hd⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose d hd using hthr
  set ℓ := d 1 with hℓ
  have hfl : ∀ k : Fin ℓ, ⌊(r:ℝ) * (1 - p) ^ (ℓ - k.val)⌋₊ < r := by
    intro k
    rw [Nat.floor_lt (by positivity)]
    have : (1 - p) ^ (ℓ - k.val) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
    nlinarith
  let a : Fin ℓ → Fin r := fun k => ⟨⌊(r:ℝ) * (1 - p) ^ (ℓ - k.val)⌋₊, hfl k⟩
  have ha : Monotone a := by
    intro k k' hkk'
    show ⌊(r:ℝ) * (1 - p) ^ (ℓ - k.val)⌋₊ ≤ ⌊(r:ℝ) * (1 - p) ^ (ℓ - k'.val)⌋₊
    apply Nat.floor_le_floor
    have hk : k.val ≤ k'.val := hkk'
    have := pow_le_pow_of_le_one hq0.le hq1.le (show ℓ - k'.val ≤ ℓ - k.val by omega)
    nlinarith
  -- i ≤ a k iff k lies in the last d i positions
  have hak : ∀ i : ℕ, 1 ≤ i → i ≤ r → ∀ k : Fin ℓ, (i ≤ (a k).val ↔ ℓ - d i ≤ k.val) := by
    intro i hi1 hir k
    show i ≤ ⌊(r:ℝ) * (1 - p) ^ (ℓ - k.val)⌋₊ ↔ _
    rw [Nat.le_floor_iff (by positivity), ← div_le_iff₀' hr, hd i hi1 hir]
    have := k.isLt
    omega
  have hdl : ∀ i : ℕ, 1 ≤ i → i ≤ r → d i ≤ ℓ := by
    intro i hi1 hir
    have h1 := (hd i hi1 hir (d i)).mpr le_rfl
    have hi : (1:ℝ) ≤ i := by exact_mod_cast hi1
    have : ((1:ℕ):ℝ) / r ≤ (1 - p) ^ d i := by
      calc ((1:ℕ):ℝ) / r ≤ (i:ℝ) / r := by
            push_cast; exact div_le_div_of_nonneg_right hi hr.le
        _ ≤ _ := h1
    exact (hd 1 le_rfl (Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)) (d i)).mp this
  let G : ℕ → ℝ := fun j => wProb (bern p) (fun y : Fin ℓ → Bool => (maxSel a y).val < j)
  have hG : ∀ j : ℕ, 1 ≤ j → j ≤ r → G j = (1 - p) ^ d j := by
    intro j hj1 hjr
    have e1 : G j = wProb (bern p) (fun y : Fin ℓ → Bool =>
        ∀ k ∈ Finset.univ.filter (fun k : Fin ℓ => ℓ - d j ≤ k.val), y k = false) := by
      show wProb _ _ = wProb _ _
      congr 1
      funext y
      apply propext
      rw [maxSel_lt_iff a ha j hj1]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact forall_congr' fun k => imp_congr_left (hak j hj1 hjr k)
    rw [e1, wProb_allFalse, card_ge]
    congr 1
    have := hdl j hj1 hjr
    omega
  have hG0 : G 0 = 0 := by
    simp [G, wProb]
  have hbound : ∀ j : ℕ, j ≤ r → (j:ℝ) / r ≤ G j ∧ G j ≤ (j:ℝ) / r + p := by
    intro j hjr
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [hG0, hp0.le]
    · rw [hG j hj hjr]
      have h1 := (hd j hj hjr (d j)).mpr le_rfl
      have h2 : ¬ ((j:ℝ) / r ≤ (1 - p) ^ (d j + 1)) := by
        rw [hd j hj hjr]; omega
      push Not at h2
      have h3 : (1 - p) ^ d j ≤ 1 := pow_le_one₀ hq0.le hq1.le
      rw [pow_succ] at h2
      refine ⟨h1, ?_⟩
      nlinarith
  refine ⟨ℓ, a, ha, fun i => ?_⟩
  have hsel : selLaw p a i = G (i.val + 1) - G i.val := by
    have := wProb_split (bern p) (maxSel a) i.val
    have e : selLaw p a i = wProb (bern p) (fun y : Fin ℓ → Bool => (maxSel a y).val = i.val) := by
      unfold selLaw
      congr 1
      funext y
      exact propext Fin.ext_iff
    rw [e]
    simp only [G]
    linarith
  have hb1 := hbound (i.val + 1) i.isLt
  have hb0 := hbound i.val i.isLt.le
  rw [hsel, abs_le]
  push_cast at hb1
  have : ((i.val:ℝ) + 1) / r = (i.val:ℝ) / r + 1 / r := by ring
  constructor <;> linarith
