-- Prove2me | solution 1 for OWFLocalDesc.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:40:32.847728+00:00
-- url     : https://prove2.me/submissions/46144032-f5df-4aed-b93c-d2403d4bbcb6

import Mathlib
import Definitions.hex_ac.hex_84.Def_OWFLocalDesc_pSC

set_option autoImplicit false

namespace OWFLocalDesc.OWF31Lib

/-- `L`-bit little-endian encoding of a natural number. -/
def encNat (L i : ℕ) : List Bool := List.ofFn (fun j : Fin L => i.testBit j)

lemma encNat_length (L i : ℕ) : (encNat L i).length = L := by simp [encNat]

lemma encNat_inj {L i i' : ℕ} (hi : i < 2 ^ L) (hi' : i' < 2 ^ L)
    (h : encNat L i = encNat L i') : i = i' := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < L
  · have := congrArg (fun l => l[j]?) h
    simp [encNat, hj] at this
    exact this
  · push Not at hj
    have h1 : i < 2 ^ j := lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) hj)
    have h2 : i' < 2 ^ j := lt_of_lt_of_le hi' (Nat.pow_le_pow_right (by norm_num) hj)
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

variable {m : ℕ}

noncomputable def idx (A : Finset (Fin m)) : ℕ :=
  (Finset.powersetCard A.card (Finset.univ : Finset (Fin m))).toList.idxOf A

lemma mem_list (A : Finset (Fin m)) :
    A ∈ (Finset.powersetCard A.card (Finset.univ : Finset (Fin m))).toList := by
  simp

lemma idx_lt (A : Finset (Fin m)) : idx A < m.choose A.card := by
  have := (List.idxOf_lt_length_iff).mpr (mem_list A)
  unfold idx
  simpa [Finset.length_toList, Finset.card_powersetCard] using this

lemma idx_inj {A A' : Finset (Fin m)} (hc : A.card = A'.card) (h : idx A = idx A') : A = A' := by
  unfold idx at h
  rw [hc] at h
  have hm := mem_list A
  rw [hc] at hm
  exact (List.idxOf_inj hm).mp h

noncomputable def enc (c : Certificate m) : List Bool :=
  encNat (Nat.clog 2 (m + 1)) c.A.card ++
    (encNat (Nat.clog 2 (m.choose c.A.card)) (idx c.A) ++ (c.tags ++ c.prog))

lemma enc_length (c : Certificate m) : (enc c).length = price c := by
  simp [enc, encNat_length, price, c.tags_length]; ring

lemma enc_inj : Function.Injective (enc (m := m)) := by
  intro c c' h
  unfold enc at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [encNat_length])
  have hk : c.A.card = c'.A.card := by
    have hlt : ∀ c : Certificate m, c.A.card < 2 ^ Nat.clog 2 (m + 1) := fun c =>
      lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.card_le_univ _ |>.trans (by simp)))
        (Nat.le_pow_clog (by norm_num) _)
    exact encNat_inj (hlt c) (hlt c') h1
  obtain ⟨h3, h4⟩ := List.append_inj h2 (by simp [encNat_length, hk])
  have hA : c.A = c'.A := by
    have hlt : ∀ c : Certificate m,
        idx c.A < 2 ^ Nat.clog 2 (m.choose c.A.card) := fun c =>
      lt_of_lt_of_le (idx_lt c.A) (Nat.le_pow_clog (by norm_num) _)
    have h3' := h3
    rw [hk] at h3'
    have := hlt c
    rw [hk] at this
    exact idx_inj hk (encNat_inj this (hlt c') h3')
  obtain ⟨h5, h6⟩ := List.append_inj h4 (by rw [c.tags_length, c'.tags_length, hk])
  cases c; cases c'
  simp_all

lemma geom (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

lemma lists_le (s : ℕ) : {l : List Bool | l.length ≤ s}.encard ≤ ((2 ^ (s + 1) : ℕ) : ℕ∞) := by
  classical
  set F : Finset (List Bool) := (Finset.range (s + 1)).biUnion
    (fun L => (Finset.univ : Finset (Fin L → Bool)).image List.ofFn) with hF
  have hsub : {l : List Bool | l.length ≤ s} ⊆ ↑F := by
    intro l hl
    simp only [Set.mem_setOf_eq] at hl
    simp only [hF, Finset.coe_biUnion, Finset.coe_range, Set.mem_iUnion, Set.mem_Iio,
      Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    exact ⟨l.length, by omega, fun j => l[j], List.ofFn_getElem⟩
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  have : F.card ≤ 2 ^ (s + 1) := by
    refine (Finset.card_biUnion_le).trans ?_
    refine le_trans (Finset.sum_le_sum (fun L _ => Finset.card_image_le)) ?_
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact (geom (s + 1)).le
  exact_mod_cast this

lemma certs_le (s : ℕ) :
    {c : Certificate m | price c ≤ s}.encard ≤ ((2 ^ (s + 1) : ℕ) : ℕ∞) := by
  refine le_trans (Set.encard_le_encard_of_injOn (f := enc) (t := {l | l.length ≤ s}) ?_
    (enc_inj.injOn)) (lists_le s)
  intro c hc
  simp only [Set.mem_setOf_eq] at hc ⊢
  rw [enc_length]; exact hc

lemma gmin_le {U : Decoder} {t n : ℕ} {x : Fin m → Fin n → Bool} {y : Fin m → Bool}
    {w : List Bool} {s : ℕ} (h : gmin U t x y w ≤ (s : ℕ∞)) :
    ∃ c, ValidOn U t x y w c ∧ price c ≤ s := by
  have h' : gmin U t x y w < ((s + 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt h (by exact_mod_cast Nat.lt_succ_self s)
  unfold gmin at h'
  obtain ⟨c, hc⟩ := iInf_lt_iff.mp h'
  obtain ⟨hv, hp⟩ := iInf_lt_iff.mp hc
  exact ⟨c, hv, by exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hp)⟩

lemma pSC_le {U : Decoder} {t n : ℕ} {θ : ℝ} {x : Fin m → Fin n → Bool} {y : Fin m → Bool}
    {s : ℕ} (h : pSC U t θ x y ≤ (s : ℕ∞)) : θ ≤ tapeProb U t x y s := by
  have h' : pSC U t θ x y < ((s + 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt h (by exact_mod_cast Nat.lt_succ_self s)
  unfold pSC at h'
  obtain ⟨s', hs'⟩ := iInf_lt_iff.mp h'
  obtain ⟨hθ, hlt⟩ := iInf_lt_iff.mp hs'
  have hss : s' ≤ s := Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
  refine hθ.trans ?_
  unfold tapeProb
  apply div_le_div_of_nonneg_right _ (by positivity)
  classical
  exact_mod_cast Finset.card_le_card (fun w hw => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.trans (by exact_mod_cast hss))

end OWFLocalDesc.OWF31Lib

open OWFLocalDesc in
theorem solution (U : Decoder) :
    (∀ (t m n : ℕ), 1 ≤ t → 1 ≤ m → ∀ (x : Fin m → Fin n → Bool) (s : ℕ) (θ : ℝ), 0 < θ → θ ≤ 1 →
      (((Finset.univ.filter fun y : Fin m → Bool => pSC U t θ x y ≤ (s : ℕ∞)).card : ℝ) ≤
        (2 : ℝ) ^ (s + 1) / θ)) ∧
    ∀ m : ℕ, 1 ≤ m → ∀ s : ℕ,
      {c : Certificate m | price c ≤ s}.encard ≤ ((2 ^ (s + 1) : ℕ) : ℕ∞) := by
  refine ⟨?_, fun m _ s => OWF31Lib.certs_le s⟩
  intro t m n _ _ x s θ hθ _
  classical
  set Y := Finset.univ.filter fun y : Fin m → Bool => pSC U t θ x y ≤ (s : ℕ∞) with hY
  -- per tape: few labelings have a cheap valid certificate
  have hw : ∀ w : Fin t → Bool,
      ((Finset.univ.filter fun y : Fin m → Bool =>
        gmin U t x y (List.ofFn w) ≤ (s : ℕ∞)).card : ℝ) ≤ (2 : ℝ) ^ (s + 1) := by
    intro w
    set Yw := Finset.univ.filter fun y : Fin m → Bool => gmin U t x y (List.ofFn w) ≤ (s : ℕ∞)
    have hex : ∀ y ∈ Yw, ∃ c, ValidOn U t x y (List.ofFn w) c ∧ price c ≤ s := by
      intro y hy
      simp only [Yw, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact OWF31Lib.gmin_le hy
    let f : (Fin m → Bool) → Certificate m := fun y =>
      if h : y ∈ Yw then Classical.choose (hex y h) else ⟨∅, [], rfl, []⟩
    have hmaps : Set.MapsTo f ↑Yw {c : Certificate m | price c ≤ s} := by
      intro y hy
      simp only [Set.mem_setOf_eq, f, dif_pos (Finset.mem_coe.mp hy)]
      exact (Classical.choose_spec (hex y hy)).2
    have hinj : Set.InjOn f ↑Yw := by
      intro y hy y' hy' hyy
      have hv := (Classical.choose_spec (hex y hy)).1
      have hv' := (Classical.choose_spec (hex y' hy')).1
      simp only [f, dif_pos (Finset.mem_coe.mp hy), dif_pos (Finset.mem_coe.mp hy')] at hyy
      funext i
      rw [← hv i, ← hv' i, hyy]
    have := (Set.encard_le_encard_of_injOn hmaps hinj).trans (OWF31Lib.certs_le s)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    have : Yw.card ≤ 2 ^ (s + 1) := by exact_mod_cast this
    exact_mod_cast this
  have hsum : θ * Y.card ≤ (2 : ℝ) ^ (s + 1) := by
    calc θ * Y.card = ∑ y ∈ Y, θ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ Y, tapeProb U t x y s := Finset.sum_le_sum (fun y hy => by
          simp only [hY, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact OWF31Lib.pSC_le hy)
      _ ≤ ∑ y, tapeProb U t x y s := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun y _ _ => by unfold tapeProb; positivity)
      _ = (∑ w : Fin t → Bool, ((Finset.univ.filter fun y : Fin m → Bool =>
            gmin U t x y (List.ofFn w) ≤ (s : ℕ∞)).card : ℝ)) / (2 : ℝ) ^ t := by
          unfold tapeProb
          rw [← Finset.sum_div]
          congr 1
          simp only [Finset.card_filter, Nat.cast_sum]
          rw [Finset.sum_comm]
      _ ≤ (∑ w : Fin t → Bool, (2 : ℝ) ^ (s + 1)) / (2 : ℝ) ^ t :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum (fun w _ => hw w)) (by positivity)
      _ = (2 : ℝ) ^ (s + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          field_simp
  rw [le_div_iff₀ hθ]; linarith
