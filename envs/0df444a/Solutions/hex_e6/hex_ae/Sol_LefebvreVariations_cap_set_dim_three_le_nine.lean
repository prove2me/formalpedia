-- Prove2me | solution 1 for LefebvreVariations.cap_set_dim_three_le_nine
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T17:48:21.742604+00:00
-- url     : https://prove2.me/submissions/f95b8ddd-25a2-45c8-8aac-e0f8586d5924

import Mathlib

open Finset

namespace CapBits

/-- `f x y = (-(x + y)) mod 3` on digits. -/
def f (x y : ℕ) : ℕ := (6 - x - y) % 3

/-- Index of the third point on the line through points `a` and `b` (base-3 digits). -/
def third (a b : ℕ) : ℕ :=
  f (a % 3) (b % 3) + 3 * f (a / 3 % 3) (b / 3 % 3) + 9 * f (a / 9 % 3) (b / 9 % 3)

/-- `true` when no `k`-subset of `l` is a cap avoiding the lines through `chosen`. -/
def noCap : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => false
  | k + 1, chosen, l =>
    if l.length < k + 1 then true
    else l.all fun v => noCap k (v :: chosen)
      (l.filter fun w => v < w && chosen.all fun u => w != third u v)

theorem noCap_spec (k : ℕ) : ∀ (chosen l : List ℕ) (s : Finset ℕ),
    noCap k chosen l = true → #s = k → (∀ x ∈ s, x ∈ l) →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → third x y ∉ s) →
      (∀ u ∈ chosen, ∀ x ∈ s, third u x ∉ s) → False := by
  induction k with
  | zero => intro chosen l s h; simp [noCap] at h
  | succ k ih =>
    intro chosen l s h hs hl hcap hch
    unfold noCap at h
    split_ifs at h with hlen
    · have : #s ≤ l.length :=
        (card_le_card (fun x hx => List.mem_toFinset.mpr (hl x hx))).trans
          (List.toFinset_card_le l)
      omega
    have hne : s.Nonempty := card_pos.mp (by omega)
    set v := s.min' hne
    have hv : v ∈ s := min'_mem s hne
    have h' := List.all_eq_true.mp h v (hl v hv)
    refine ih _ _ (s.erase v) h' (by rw [card_erase_of_mem hv, hs]; rfl) ?_ ?_ ?_
    · intro x hx
      have hxs := mem_of_mem_erase hx
      have hvx : v < x := lt_of_le_of_ne (min'_le s x hxs) (ne_of_mem_erase hx).symm
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        bne_iff_ne, ne_eq]
      refine ⟨hl x hxs, hvx, fun u hu hxu => hch u hu v hv (hxu ▸ hxs)⟩
    · intro x hx y hy hxy hm
      exact hcap x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy (mem_of_mem_erase hm)
    · intro u hu x hx hm
      rcases List.mem_cons.mp hu with hu | hu
      · subst hu; exact hcap _ hv x (mem_of_mem_erase hx) (ne_of_mem_erase hx).symm (mem_of_mem_erase hm)
      · exact hch u hu x (mem_of_mem_erase hx) (mem_of_mem_erase hm)

lemma check : noCap 9 [0] (List.range' 1 26) = true := by decide +kernel

def enc (x : Fin 3 → ZMod 3) : ℕ := (x 0).val + 3 * (x 1).val + 9 * (x 2).val

lemma f_val : ∀ a b : ZMod 3, f a.val b.val = (-(a + b)).val := by decide

lemma enc_lt (x : Fin 3 → ZMod 3) : enc x < 27 := by
  have h0 := (x 0).val_lt; have h1 := (x 1).val_lt; have h2 := (x 2).val_lt
  unfold enc; omega

lemma digits (x : Fin 3 → ZMod 3) :
    enc x % 3 = (x 0).val ∧ enc x / 3 % 3 = (x 1).val ∧ enc x / 9 % 3 = (x 2).val := by
  have h0 := (x 0).val_lt; have h1 := (x 1).val_lt; have h2 := (x 2).val_lt
  unfold enc; omega

lemma enc_inj {x y : Fin 3 → ZMod 3} (h : enc x = enc y) : x = y := by
  obtain ⟨a0, a1, a2⟩ := digits x
  obtain ⟨b0, b1, b2⟩ := digits y
  funext i
  fin_cases i <;> apply ZMod.val_injective <;> simp <;> omega

lemma third_enc (x y : Fin 3 → ZMod 3) : third (enc x) (enc y) = enc (-(x + y)) := by
  obtain ⟨a0, a1, a2⟩ := digits x
  obtain ⟨b0, b1, b2⟩ := digits y
  rw [third, a0, a1, a2, b0, b1, b2, f_val, f_val, f_val]
  simp [enc]

lemma enc_zero : enc 0 = 0 := by simp [enc]

/-- No cap of 10 points contains the origin. -/
theorem no_cap_zero (C : Finset (Fin 3 → ZMod 3))
    (hcap : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x + y + z = 0 → x = y) (h0 : (0 : Fin 3 → ZMod 3) ∈ C)
    (hC : #C = 10) : False := by
  have key : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, third (enc x) (enc y) = enc z → x = y := by
    intro x hx y hy z hz h
    rw [third_enc] at h
    refine hcap x hx y hy z hz ?_
    rw [← enc_inj h]; abel
  refine noCap_spec 9 [0] (List.range' 1 26) ((C.erase 0).image enc) check ?_ ?_ ?_ ?_
  · rw [card_image_of_injective _ (fun x y h => enc_inj h), card_erase_of_mem h0, hC]
  · intro n hn
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
    have hx0 : enc x ≠ 0 := fun h => ne_of_mem_erase hx (enc_inj (h.trans enc_zero.symm))
    have := enc_lt x
    simp only [List.mem_range'_1]; omega
  · intro n hn m hm hnm ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hm
    obtain ⟨z, hz, hze⟩ := mem_image.mp ht
    exact hnm (congrArg enc (key x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) z
      (mem_of_mem_erase hz) hze.symm))
  · intro u hu n hn ht
    rw [List.mem_singleton.mp hu] at ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
    obtain ⟨z, hz, hze⟩ := mem_image.mp ht
    rw [← enc_zero] at hze
    exact ne_of_mem_erase hx (key 0 h0 x (mem_of_mem_erase hx) z (mem_of_mem_erase hz) hze.symm).symm

lemma three_smul (a : Fin 3 → ZMod 3) : a + a + a = 0 := by
  funext i
  have : ∀ t : ZMod 3, t + t + t = 0 := by decide
  exact this (a i)

end CapBits

open CapBits in
theorem solution
    (A : Finset (Fin 3 → ZMod 3))
    (hcap : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y) :
    A.card ≤ 9 := by
  by_contra hA
  obtain ⟨B, hBA, hB⟩ := exists_subset_card_eq (s := A) (n := 10) (by omega)
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < #B by omega)
  refine no_cap_zero (B.image (· - a)) ?_ (mem_image.mpr ⟨a, ha, sub_self a⟩) ?_
  · intro x hx y hy z hz h
    obtain ⟨x, hx', rfl⟩ := mem_image.mp hx
    obtain ⟨y, hy', rfl⟩ := mem_image.mp hy
    obtain ⟨z, hz', rfl⟩ := mem_image.mp hz
    have h3 := three_smul a
    rw [hcap x (hBA hx') y (hBA hy') z (hBA hz') (by
      calc x + y + z = (x - a + (y - a) + (z - a)) + (a + a + a) := by abel
        _ = 0 := by rw [h, h3, add_zero])]
  · rw [card_image_of_injective _ (sub_left_injective), hB]

