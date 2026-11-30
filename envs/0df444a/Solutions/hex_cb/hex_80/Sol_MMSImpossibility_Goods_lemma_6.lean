-- Prove2me | solution 1 for MMSImpossibility.Goods.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:12:13.547082+00:00
-- url     : https://prove2.me/submissions/5474c409-49df-48a6-aaf4-0fad913ccd5f

import Mathlib
import Definitions.hex_4e.hex_1c.Def_MMSImpossibility_Goods_Instance
import Definitions.hex_6c.hex_4e.Def_MMSImpossibility_Goods_Base
import Theorems.hex_77.hex_5f.Thm_LittleCharity_MMS_mms_le_average

namespace CFAux

open MMSImpossibility.Goods MMSImpossibility.Goods.Base

theorem n_bound (n : ℕ) (hn : 2 ^ 16 ≤ n) : 2 * kOf n + 2 ≤ n := by
  have hc : 16 ≤ Nat.clog 2 n := by
    have := Nat.clog_mono_right 2 hn
    rwa [Nat.clog_pow 2 16 (by norm_num)] at this
  have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := n) (by omega)
  have key : ∀ c : ℕ, 16 ≤ c → 16 * c + 2 ≤ 2 ^ (c - 1) := by
    intro c hc
    induction c, hc using Nat.le_induction with
    | base => norm_num
    | succ c hc ih =>
      have : 2 ^ (c + 1 - 1) = 2 * 2 ^ (c - 1) := by
        rw [show c + 1 - 1 = (c - 1) + 1 by omega, pow_succ]; ring
      rw [this]; omega
  have := key _ hc
  unfold kOf
  rw [Nat.pred_eq_sub_one] at hlt
  omega

theorem sum_labelSet {k : ℕ} {M : Type*} [AddCommMonoid M] (a : Fin k → Fin 2)
    (f : Fin (2 * k) → M) :
    ∑ j ∈ labelSet a, f j =
      ∑ h : Fin k, f ⟨2 * h.val + (a h).val, by have := h.isLt; have := (a h).isLt; omega⟩ := by
  unfold labelSet
  rw [Finset.sum_image]
  intro x _ y _ hxy
  have := (a x).isLt; have := (a y).isLt
  have h := congrArg Fin.val hxy
  simp only at h
  exact Fin.ext (by omega)

theorem card_labelSet {k : ℕ} (a : Fin k → Fin 2) : (labelSet a).card = k := by
  have := sum_labelSet a (fun _ => (1 : ℕ))
  simpa using this

theorem sum_id_real (k : ℕ) : ∑ h : Fin k, ((h : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun h => ((h : ℕ) : ℝ))]
  have h2 := Finset.sum_range_id_mul_two k
  have : ((∑ i ∈ Finset.range k, i : ℕ) : ℝ) * 2 = (k : ℝ) * ((k : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · have := congrArg (fun x : ℕ => (x : ℝ)) h2
      simp only [Nat.cast_mul, Nat.cast_ofNat] at this
      rw [this, Nat.cast_sub (by omega)]; simp
  push_cast at this
  linarith

theorem sum_xw (k r : ℕ) (hr : k = 2 * r) (a : Fin k → Fin 2) (ha : a ∈ balancedWords k) :
    ∑ j ∈ labelSet a, xw k j = Uw k := by
  rw [sum_labelSet]
  unfold xw Uw
  have hb : ∑ h : Fin k, (((a h : Fin 2) : ℕ) : ℝ) = (r : ℝ) := by
    unfold balancedWords at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have := congrArg (fun x : ℕ => (x : ℝ)) ha
    push_cast at this
    rw [this, hr]; simp
  push_cast
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hb, sum_id_real]
  have : (k : ℝ) = 2 * r := by rw [hr]; push_cast; ring
  rw [nsmul_eq_mul, this]; ring


theorem kOf_cast (n : ℕ) : (kOf n : ℝ) = 8 * (Nat.clog 2 n : ℝ) := by unfold kOf; push_cast; ring

theorem clog_ge (n : ℕ) (hn : 2 ^ 16 ≤ n) : 16 ≤ Nat.clog 2 n := by
  have := Nat.clog_mono_right 2 hn
  rwa [Nat.clog_pow 2 16 (by norm_num)] at this

/-- Weights are positive multiples of `k`. -/
theorem weight_facts (n : ℕ) (hn : 2 ^ 16 ≤ n) (g : Good (kOf n)) :
    0 < weight g ∧ ∃ z : ℤ, weight g = (kOf n : ℝ) * z := by
  have hc : (16 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by exact_mod_cast clog_ge n hn
  set c : ℝ := (Nat.clog 2 n : ℝ) with hcdef
  have hk := kOf_cast n
  cases g with
  | Z j =>
    simp only [weight, Tw, Hw]; rw [hk]
    refine ⟨by nlinarith, 68 * (8 * Nat.clog 2 n) ^ 2 - 17 * (8 * Nat.clog 2 n), ?_⟩
    push_cast; ring
  | X j =>
    simp only [weight, xw]; rw [hk]
    have : (0 : ℝ) ≤ (j : ℕ) := by positivity
    refine ⟨by nlinarith, 6 * (8 * Nat.clog 2 n) + (j : ℕ), ?_⟩
    push_cast; ring
  | Y j =>
    simp only [weight, xw, Hw]
    have hj : ((j : ℕ) : ℝ) < kOf n * 2 := by
      have := j.isLt; exact_mod_cast (by omega : (j : ℕ) < kOf n * 2)
    rw [hk] at hj ⊢
    refine ⟨by nlinarith, 11 * (8 * Nat.clog 2 n) - (j : ℕ), ?_⟩
    push_cast; ring
  | G h =>
    simp only [weight, Hw]; rw [hk]
    refine ⟨by nlinarith, 17 * (8 * Nat.clog 2 n), ?_⟩
    push_cast; ring
  | P =>
    simp only [weight, Tw, Hw, Uw]; rw [hk]
    refine ⟨by nlinarith, 61 * (8 * Nat.clog 2 n) ^ 2 + 4 * Nat.clog 2 n, ?_⟩
    push_cast; ring
  | Q =>
    simp only [weight, Tw, Hw, Uw]; rw [hk]
    refine ⟨by nlinarith, 58 * (8 * Nat.clog 2 n) ^ 2 - 4 * Nat.clog 2 n, ?_⟩
    push_cast; ring
  | D t =>
    simp only [weight, Tw, Hw]; rw [hk]
    refine ⟨by nlinarith, 68 * (8 * Nat.clog 2 n) ^ 2, ?_⟩
    push_cast; ring

/-- Item values are positive integers. -/
theorem itemValue_facts (n : ℕ) (hn : 2 ^ 16 ≤ n) (S : Finset (Fin (2 * kOf n)))
    (g : Good (kOf n)) : ∃ z : ℤ, 0 < z ∧ itemValue S g = z := by
  obtain ⟨hpos, z, hz⟩ := weight_facts n hn g
  have hk128 : (128 : ℝ) ≤ kOf n := by
    have := clog_ge n hn; rw [kOf_cast]; have : (16 : ℝ) ≤ Nat.clog 2 n := by exact_mod_cast this
    linarith
  -- weight ≥ k since it is a positive multiple of k
  have hz1 : (1 : ℤ) ≤ z := by
    by_contra h
    have : z ≤ 0 := by omega
    have : (z : ℝ) ≤ 0 := by exact_mod_cast this
    nlinarith
  have hwk : (kOf n : ℝ) ≤ weight g := by
    rw [hz]; have : (1 : ℝ) ≤ z := by exact_mod_cast hz1
    nlinarith
  have hkZ : (128 : ℤ) ≤ (kOf n : ℤ) := by exact_mod_cast (by unfold kOf; have := clog_ge n hn; omega : 128 ≤ kOf n)
  unfold itemValue
  cases g with
  | X j =>
    simp only [corr]; split_ifs
    · exact ⟨3 * (kOf n * z), by nlinarith, by rw [hz]; push_cast; ring⟩
    · exact ⟨3 * (kOf n * z) - 1, by nlinarith, by rw [hz]; push_cast; ring⟩
  | Y j =>
    simp only [corr]; split_ifs
    · exact ⟨3 * (kOf n * z) + 1, by nlinarith, by rw [hz]; push_cast; ring⟩
    · exact ⟨3 * (kOf n * z), by nlinarith, by rw [hz]; push_cast; ring⟩
  | Z j => exact ⟨3 * (kOf n * z) + 1, by nlinarith, by simp only [corr]; rw [hz]; push_cast; ring⟩
  | G h => exact ⟨3 * (kOf n * z) - 1, by nlinarith, by simp only [corr]; rw [hz]; push_cast; ring⟩
  | P => exact ⟨3 * (kOf n * z), by nlinarith, by simp only [corr]; rw [hz]; push_cast; ring⟩
  | Q =>
    refine ⟨3 * (kOf n * z) - kOf n, by nlinarith, by simp only [corr]; rw [hz]; push_cast; ring⟩
  | D t => exact ⟨3 * (kOf n * z), by nlinarith, by simp only [corr]; rw [hz]; push_cast; ring⟩

theorem total_weight (n : ℕ) (hn : 2 ^ 16 ≤ n) :
    weightB (Finset.univ : Finset (Fin (n + 5 * kOf n))) = (n : ℝ) * Tw (kOf n) := by
  have hb := n_bound n hn
  unfold weightB
  rw [sum_univ_decode n (kOf n) hb weight]
  simp only [weight]
  have hxy : ∑ j : Fin (2 * kOf n), xw (kOf n) j + ∑ j : Fin (2 * kOf n), (Hw (kOf n) - xw (kOf n) j)
      = ∑ j : Fin (2 * kOf n), Hw (kOf n) := by
    rw [← Finset.sum_add_distrib]; congr 1; ext j; ring
  rw [add_assoc (∑ j : Fin (2 * kOf n), (Tw (kOf n) - Hw (kOf n))), hxy]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  unfold Tw
  push_cast; ring

theorem total_corr (n : ℕ) (hn : 2 ^ 16 ≤ n) (a : Fin (kOf n) → Fin 2) :
    corrB (labelSet a) (Finset.univ : Finset (Fin (n + 5 * kOf n))) = 0 := by
  have hb := n_bound n hn
  unfold corrB
  rw [sum_univ_decode n (kOf n) hb (corr (labelSet a))]
  simp only [corr]
  have hxy : ∑ j : Fin (2 * kOf n), (if j ∈ labelSet a then (0 : ℝ) else -1) +
      ∑ j : Fin (2 * kOf n), (if j ∈ labelSet a then (1 : ℝ) else 0) =
      ∑ j : Fin (2 * kOf n), (2 * (if j ∈ labelSet a then (1 : ℝ) else 0) - 1) := by
    rw [← Finset.sum_add_distrib]; congr 1; ext j; split_ifs <;> ring
  rw [add_assoc (∑ j : Fin (2 * kOf n), (1 : ℝ)), hxy, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range,
    nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter, card_labelSet]
  push_cast; ring

theorem total_value (n : ℕ) (hn : 2 ^ 16 ≤ n) (a : Fin (kOf n) → Fin 2) :
    ∑ i : Fin (n + 5 * kOf n), itemValue (labelSet a) (decode n (kOf n) i) =
      (n : ℝ) * mu (kOf n) := by
  have h1 := total_weight n hn
  have h2 := total_corr n hn a
  unfold weightB at h1; unfold corrB at h2
  unfold itemValue mu
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]; ring

end CFAux

namespace CFAux6

open MMSImpossibility.Goods MMSImpossibility.Goods.Base LittleCharity.MMS

/-- The bundle index of each good in the MMS partition of Lemma 6. -/
def lab (n k : ℕ) (a : Fin k → Fin 2) (S : Finset (Fin (2 * k))) : Good k → ℕ
  | .Z j => j
  | .X j => if j ∈ S then n - 2 else j
  | .Y j => if j ∈ S then n - 1 else j
  | .G h => 2 * h.val + (a h).val
  | .P => n - 2
  | .Q => n - 1
  | .D t => 2 * k + t

theorem lab_lt (n : ℕ) (hn : 2 ^ 16 ≤ n) (a : Fin (kOf n) → Fin 2) (i : Fin (n + 5 * kOf n)) :
    lab n (kOf n) a (labelSet a) (decode n (kOf n) i) < n := by
  have hb := CFAux.n_bound n hn
  have hv := valid_decode n (kOf n) i
  cases hd : decode n (kOf n) i with
  | Z j => simp only [lab]; have := j.isLt; omega
  | X j => simp only [lab]; have := j.isLt; split_ifs <;> omega
  | Y j => simp only [lab]; have := j.isLt; split_ifs <;> omega
  | G h => simp only [lab]; have := h.isLt; have := (a h).isLt; omega
  | P => simp only [lab]; omega
  | Q => simp only [lab]; omega
  | D t => rw [hd] at hv; simp only [Valid] at hv; simp only [lab]; omega

def labF (n : ℕ) (hn : 2 ^ 16 ≤ n) (a : Fin (kOf n) → Fin 2) :
    Fin (n + 5 * kOf n) → Fin n :=
  fun i => ⟨lab n (kOf n) a (labelSet a) (decode n (kOf n) i), lab_lt n hn a i⟩

theorem bundle_value_gen (n k : ℕ) (hb : 2 * k + 2 ≤ n) (a : Fin k → Fin 2)
    (S : Finset (Fin (2 * k))) (hS : S = labelSet a) (hcs : S.card = k)
    (hU : ∑ j ∈ S, xw k j = Uw k) (b : Fin n) :
    ∑ g : Fin (n + 5 * k), (fun x : Good k =>
      if lab n k a S x = b.val then itemValue S x else 0) (decode n k g) = 3 * Tw k := by
  refine (sum_univ_decode n k hb (fun x : Good k =>
    if lab n k a S x = b.val then itemValue S x else 0)).trans ?_
  have hbn := b.isLt
  -- membership in S
  have memS : ∀ j : Fin (2 * k), j ∈ S ↔ ∃ h : Fin k, 2 * h.val + (a h).val = j.val := by
    intro j; rw [hS]; unfold labelSet; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, hh⟩; exact ⟨h, by rw [← hh]⟩
    · rintro ⟨h, hh⟩; exact ⟨h, Fin.ext hh⟩
  by_cases hb1 : b.val < 2 * k
  · -- a bundle containing Z_b
    set jb : Fin (2 * k) := ⟨b.val, hb1⟩
    have hZ : ∑ j : Fin (2 * k), (if lab n k a S (.Z j) = b.val then itemValue S (.Z j) else 0) =
        itemValue S (.Z jb) := by
      rw [Finset.sum_eq_single_of_mem jb (Finset.mem_univ _)]
      · rw [if_pos (by simp only [lab, jb])]
      · intro j _ hj; rw [if_neg]; simp only [lab]; intro h; exact hj (Fin.ext h)
    have hP : (if lab n k a S (.P : Good k) = b.val then itemValue S (.P : Good k) else 0) = 0 := by
      rw [if_neg]; simp only [lab]; omega
    have hQ : (if lab n k a S (.Q : Good k) = b.val then itemValue S (.Q : Good k) else 0) = 0 := by
      rw [if_neg]; simp only [lab]; omega
    have hD : ∑ t ∈ Finset.range (n - 2 * k - 2),
        (if lab n k a S (.D t : Good k) = b.val then itemValue S (.D t : Good k) else 0) = 0 :=
      Finset.sum_eq_zero fun t _ => by rw [if_neg]; simp only [lab]; omega
    rw [hZ, hP, hQ, hD]
    by_cases hbS : jb ∈ S
    · obtain ⟨h0, hh0⟩ := (memS jb).1 hbS
      have hX : ∑ j : Fin (2 * k), (if lab n k a S (.X j) = b.val then
          itemValue S (.X j) else 0) = 0 := Finset.sum_eq_zero fun j _ => by
        rw [if_neg]; simp only [lab]; split_ifs with hj
        · omega
        · intro h; apply hj; have : j = jb := Fin.ext h; rw [this]; exact hbS
      have hY : ∑ j : Fin (2 * k), (if lab n k a S (.Y j) = b.val then
          itemValue S (.Y j) else 0) = 0 := Finset.sum_eq_zero fun j _ => by
        rw [if_neg]; simp only [lab]; split_ifs with hj
        · omega
        · intro h; apply hj; have : j = jb := Fin.ext h; rw [this]; exact hbS
      have hG : ∑ h : Fin k, (if lab n k a S (.G h) = b.val then itemValue S (.G h) else 0) =
          itemValue S (.G h0) := by
        rw [Finset.sum_eq_single_of_mem h0 (Finset.mem_univ _)]
        · rw [if_pos (by simp only [lab]; simp only [jb] at hh0; exact hh0)]
        · intro h _ hne; rw [if_neg]; simp only [lab]; intro hh
          apply hne; have := (a h).isLt; have := (a h0).isLt
          simp only [jb] at hh0
          exact Fin.ext (by omega)
      rw [hX, hY, hG]
      simp only [itemValue, weight, corr]
      unfold Tw; ring
    · have hX : ∑ j : Fin (2 * k), (if lab n k a S (.X j) = b.val then
          itemValue S (.X j) else 0) = itemValue S (.X jb) := by
        rw [Finset.sum_eq_single_of_mem jb (Finset.mem_univ _)]
        · rw [if_pos (by simp only [lab, if_neg hbS, jb])]
        · intro j _ hj; rw [if_neg]; simp only [lab]; split_ifs
          · omega
          · intro h; exact hj (Fin.ext h)
      have hY : ∑ j : Fin (2 * k), (if lab n k a S (.Y j) = b.val then
          itemValue S (.Y j) else 0) = itemValue S (.Y jb) := by
        rw [Finset.sum_eq_single_of_mem jb (Finset.mem_univ _)]
        · rw [if_pos (by simp only [lab, if_neg hbS, jb])]
        · intro j _ hj; rw [if_neg]; simp only [lab]; split_ifs
          · omega
          · intro h; exact hj (Fin.ext h)
      have hG : ∑ h : Fin k, (if lab n k a S (.G h) = b.val then itemValue S (.G h) else 0)
          = 0 := Finset.sum_eq_zero fun h _ => by
        rw [if_neg]; simp only [lab]; intro hh; exact hbS ((memS jb).2 ⟨h, hh⟩)
      rw [hX, hY, hG]
      simp only [itemValue, weight, corr, if_neg hbS]
      unfold Tw; ring
  · -- no Z, X (outside S), Y (outside S), G
    have hZ : ∑ j : Fin (2 * k), (if lab n k a S (.Z j) = b.val then itemValue S (.Z j) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [if_neg]; simp only [lab]; have := j.isLt; omega
    have hG : ∑ h : Fin k, (if lab n k a S (.G h) = b.val then itemValue S (.G h) else 0)
        = 0 := Finset.sum_eq_zero fun h _ => by
      rw [if_neg]; simp only [lab]; have := h.isLt; have := (a h).isLt; omega
    rw [hZ, hG]
    have hXS : ∀ F : Fin (2 * k) → ℝ, ∑ j : Fin (2 * k),
        (if lab n k a S (.X j) = b.val then F j else 0) =
          if n - 2 = b.val then ∑ j ∈ S, F j else 0 := by
      intro F
      rw [← Finset.sum_filter, Finset.filter_congr (q := fun j => j ∈ S ∧ n - 2 = b.val)
        (fun j _ => by simp only [lab]; split_ifs with h1 <;> simp [h1] <;> omega)]
      split_ifs with h
      · simp [h, Finset.filter_mem_eq_inter]
      · simp [h]
    have hYS : ∀ F : Fin (2 * k) → ℝ, ∑ j : Fin (2 * k),
        (if lab n k a S (.Y j) = b.val then F j else 0) =
          if n - 1 = b.val then ∑ j ∈ S, F j else 0 := by
      intro F
      rw [← Finset.sum_filter, Finset.filter_congr (q := fun j => j ∈ S ∧ n - 1 = b.val)
        (fun j _ => by simp only [lab]; split_ifs with h1 <;> simp [h1] <;> omega)]
      split_ifs with h
      · simp [h, Finset.filter_mem_eq_inter]
      · simp [h]
    rw [hXS, hYS]
    by_cases h2 : n - 2 = b.val
    · have hD : ∑ t ∈ Finset.range (n - 2 * k - 2),
          (if lab n k a S (.D t : Good k) = b.val then itemValue S (.D t : Good k) else 0) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          rw [Finset.mem_range] at ht; rw [if_neg]; simp only [lab]; omega
      have hX : ∑ j ∈ S, itemValue S (.X j) = ∑ j ∈ S, 3 * xw k j :=
        Finset.sum_congr rfl fun j hj => by simp [itemValue, weight, corr, hj]
      rw [hD, if_pos h2, if_neg (by omega), if_pos (show lab n k a S (.P : Good k) = b.val from h2), if_neg (show ¬ lab n k a S (.Q : Good k) = b.val by simp only [lab]; omega), hX, ← Finset.mul_sum, hU]
      simp only [itemValue, weight, corr]; ring
    · by_cases h1 : n - 1 = b.val
      · have hD : ∑ t ∈ Finset.range (n - 2 * k - 2),
            (if lab n k a S (.D t : Good k) = b.val then itemValue S (.D t : Good k) else 0) = 0 :=
          Finset.sum_eq_zero fun t ht => by
            rw [Finset.mem_range] at ht; rw [if_neg]; simp only [lab]; omega
        have hY : ∑ j ∈ S, itemValue S (.Y j) = ∑ j ∈ S, (3 * Hw k + 1 - 3 * xw k j) :=
          Finset.sum_congr rfl fun j hj => by simp [itemValue, weight, corr, hj]; ring
        rw [hD, if_neg h2, if_pos h1, if_neg (show ¬ lab n k a S (.P : Good k) = b.val by simp only [lab]; omega), if_pos (show lab n k a S (.Q : Good k) = b.val from h1), hY, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hU, Finset.sum_const, hcs, nsmul_eq_mul]
        simp only [itemValue, weight, corr]; unfold Tw; ring
      · have ht0 : b.val - 2 * k ∈ Finset.range (n - 2 * k - 2) := by
          rw [Finset.mem_range]; omega
        have hD : ∑ t ∈ Finset.range (n - 2 * k - 2),
            (if lab n k a S (.D t : Good k) = b.val then itemValue S (.D t : Good k) else 0) =
              itemValue S (.D (b.val - 2 * k) : Good k) := by
          rw [Finset.sum_eq_single_of_mem _ ht0]
          · rw [if_pos (by simp only [lab]; omega)]
          · intro t _ ht; rw [if_neg]; simp only [lab]; omega
        rw [hD, if_neg h2, if_neg h1, if_neg (show ¬ lab n k a S (.P : Good k) = b.val by simp only [lab]; omega), if_neg (show ¬ lab n k a S (.Q : Good k) = b.val by simp only [lab]; omega)]
        simp only [itemValue, weight, corr]; ring

end CFAux6

open MMSImpossibility.Goods LittleCharity.MMS

theorem solution (n : ℕ) (hn : 2 ^ 16 ≤ n) (σ : Fin n → (Fin (kOf n) → Fin 2))
    (hσ : ∀ i, σ i ∈ balancedWords (kOf n)) (i : Fin n) :
    mms (valuation n σ i) n Finset.univ = mu (kOf n) := by
  have hb := CFAux.n_bound n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hadd : IsAdditive (valuation n σ) := by
    refine ⟨fun j S => ?_, fun j S => ?_⟩
    · unfold valuation; simp
    · unfold valuation
      refine Finset.sum_nonneg fun g _ => ?_
      obtain ⟨z, hz, hz'⟩ := CFAux.itemValue_facts n hn (labelSet (σ j)) (decode n (kOf n) g)
      rw [hz']; exact_mod_cast hz.le
  apply le_antisymm
  · refine (mms_le_average (valuation n σ) hadd i n (by omega) Finset.univ).trans (le_of_eq ?_)
    unfold valuation
    rw [CFAux.total_value n hn (σ i)]; field_simp
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    refine le_ciSup_of_le (Finite.bddAbove_range _) (CFAux6.labF n hn (σ i)) (le_ciInf fun b => ?_)
    have hgen := CFAux6.bundle_value_gen n (kOf n) hb (σ i) (labelSet (σ i)) rfl
      (CFAux.card_labelSet _)
      (CFAux.sum_xw (kOf n) (4 * Nat.clog 2 n) (by unfold kOf; ring) (σ i) (hσ i)) b
    unfold mu
    rw [← hgen]
    unfold valuation
    rw [Finset.sum_filter]
    refine le_of_eq (Finset.sum_congr rfl fun g _ => ?_)
    simp only [CFAux6.labF, Fin.ext_iff]
