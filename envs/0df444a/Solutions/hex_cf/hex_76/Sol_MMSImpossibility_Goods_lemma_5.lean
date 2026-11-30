-- Prove2me | solution 1 for MMSImpossibility.Goods.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:00:26.323456+00:00
-- url     : https://prove2.me/submissions/eb0dc0b8-897c-4aa7-bb55-a3f4ac06f29f

import Mathlib
import Definitions.hex_45.hex_8a.Def_MMSImpossibility_Goods_Code

namespace L5Aux

open Finset MMSImpossibility.Goods

/-- Numeric core: `(8r+1)·512^r ≤ 729^r` for `r ≥ 16`. -/
theorem num_ineq (r : ℕ) (hr : 16 ≤ r) : (8 * r + 1) * 512 ^ r ≤ 729 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    rw [pow_succ, pow_succ]
    have h1 : (8 * (r + 1) + 1) * 512 ≤ (8 * r + 1) * 729 := by omega
    calc (8 * (r + 1) + 1) * (512 ^ r * 512) = ((8 * (r + 1) + 1) * 512) * 512 ^ r := by ring
      _ ≤ ((8 * r + 1) * 729) * 512 ^ r := Nat.mul_le_mul_right _ h1
      _ = ((8 * r + 1) * 512 ^ r) * 729 := by ring
      _ ≤ 729 ^ r * 729 := Nat.mul_le_mul_right _ ih

/-- Binomial tail: `3^(k-s) · #{t ⊆ [k] : |t| < s} ≤ 4^k`. -/
theorem small_count (k s : ℕ) :
    3 ^ (k - s) * (univ.filter (fun t : Finset (Fin k) => t.card < s)).card ≤ 4 ^ k := by
  have hsum := Fin.sum_pow_mul_eq_add_pow (n := k) (1 : ℕ) 3
  norm_num at hsum
  rw [← hsum, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  calc ∑ _t ∈ univ.filter (fun t : Finset (Fin k) => t.card < s), 3 ^ (k - s)
      ≤ ∑ t ∈ univ.filter (fun t : Finset (Fin k) => t.card < s), 3 ^ (k - t.card) := by
        apply Finset.sum_le_sum
        intro t ht
        simp only [mem_filter] at ht
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ ∑ t : Finset (Fin k), 3 ^ (k - t.card) :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

/-- A Hamming ball (radius `< s`) in any set of words injects into the small subsets. -/
theorem ball_card (k s : ℕ) (u : Fin k → Fin 2) (L : Finset (Fin k → Fin 2)) :
    (L.filter (fun b => hammingDist u b < s)).card ≤
      (univ.filter (fun t : Finset (Fin k) => t.card < s)).card := by
  apply Finset.card_le_card_of_injOn (fun b => univ.filter (fun i => u i ≠ b i))
  · intro b hb
    simp only [coe_filter, Set.mem_ofPred_eq] at hb
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact hb.2
  · intro b _ b' _ heq
    funext i
    have := congrArg (fun t => i ∈ t) heq
    simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at this
    revert this
    generalize b i = x
    generalize b' i = y
    generalize u i = z
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp

/-- `|L_k| ≥ C(k, k/2)`. -/
theorem bal_card (k : ℕ) : k.choose (k / 2) ≤ (balancedWords k).card := by
  have hc : (powersetCard (k / 2) (univ : Finset (Fin k))).card = k.choose (k / 2) := by
    simp [card_powersetCard]
  rw [← hc]
  apply Finset.card_le_card_of_injOn
    (fun s : Finset (Fin k) => fun h => if h ∈ s then (1 : Fin 2) else 0)
  · intro s hs
    simp only [mem_coe, mem_powersetCard] at hs
    simp only [balancedWords, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    have : ∀ h : Fin k, (((if h ∈ s then (1 : Fin 2) else 0 : Fin 2)) : ℕ) =
        if h ∈ s then 1 else 0 := by
      intro h; split_ifs <;> rfl
    simp only [this]
    rw [Finset.sum_boole]
    simp [hs.2]
  · intro s _ s' _ heq
    ext h
    have := congrFun heq h
    simp only at this
    by_cases h1 : h ∈ s <;> by_cases h2 : h ∈ s' <;> simp_all

end L5Aux

open Finset MMSImpossibility.Goods L5Aux in
theorem solution (k : ℕ) (hk : 128 ≤ k) (h8 : 8 ∣ k) :
    ∃ C : Finset (Fin k → Fin 2), C ⊆ balancedWords k ∧ 2 ^ (k / 8) ≤ C.card ∧
      ∀ a ∈ C, ∀ b ∈ C, a ≠ b → k ≤ 4 * hammingDist a b := by
  obtain ⟨r, rfl⟩ := h8
  have hr : 16 ≤ r := by omega
  set L := balancedWords (8 * r) with hL
  set good : Finset (Finset (Fin (8 * r) → Fin 2)) := L.powerset.filter
    (fun C => ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 8 * r ≤ 4 * hammingDist a b) with hgood
  have hne : good.Nonempty := ⟨∅, by simp [hgood]⟩
  obtain ⟨C, hC, hmax⟩ := good.exists_max_image Finset.card hne
  simp only [hgood, mem_filter, mem_powerset] at hC
  refine ⟨C, hC.1, ?_, hC.2⟩
  -- every balanced word is close to some codeword (maximality)
  have cover : L ⊆ C.biUnion (fun c => L.filter (fun b => hammingDist c b < 2 * r)) := by
    intro w hw
    by_contra hcon
    simp only [mem_biUnion, mem_filter, not_exists, not_and] at hcon
    have hfar : ∀ c ∈ C, 2 * r ≤ hammingDist c w := fun c hc => by
      have := hcon c hc hw; omega
    have hwC : w ∉ C := fun h => by
      have := hfar w h; simp at this; omega
    have hins : insert w C ∈ good := by
      simp only [hgood, mem_filter, mem_powerset]
      refine ⟨insert_subset hw hC.1, ?_⟩
      intro a ha b hb hab
      rw [mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · have := hfar b hb; rw [hammingDist_comm] at this; omega
      · have := hfar a ha; omega
      · exact hC.2 a ha b hb hab
    have := hmax _ hins
    rw [card_insert_of_notMem hwC] at this
    omega
  set N := (univ.filter (fun t : Finset (Fin (8 * r)) => t.card < 2 * r)).card with hN
  have hLC : L.card ≤ C.card * N := by
    calc L.card ≤ (C.biUnion (fun c => L.filter (fun b => hammingDist c b < 2 * r))).card :=
          card_le_card cover
      _ ≤ ∑ c ∈ C, (L.filter (fun b => hammingDist c b < 2 * r)).card := card_biUnion_le
      _ ≤ ∑ _c ∈ C, N := sum_le_sum (fun c _ => ball_card _ _ c L)
      _ = C.card * N := by rw [sum_const, smul_eq_mul]
  have hcent : 4 ^ (4 * r) ≤ (8 * r + 1) * L.card := by
    have h1 := Nat.four_pow_le_two_mul_add_one_mul_central_binom (4 * r)
    have h2 := bal_card (8 * r)
    have e1 : 2 * (4 * r) = 8 * r := by ring
    have e2 : 8 * r / 2 = 4 * r := by omega
    rw [e1] at h1; rw [e2] at h2
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  have hsc := small_count (8 * r) (2 * r)
  rw [← hN] at hsc
  have e3 : 8 * r - 2 * r = 6 * r := by omega
  rw [e3] at hsc
  have e4 : 8 * r / 8 = r := by omega
  rw [e4]
  by_contra hlt
  push Not at hlt
  have hnum := num_ineq r hr
  -- 256^r·729^r ≤ (8r+1)·|C|·65536^r
  have hA : 4 ^ (4 * r) * 3 ^ (6 * r) ≤ (8 * r + 1) * C.card * 4 ^ (8 * r) := by
    calc 4 ^ (4 * r) * 3 ^ (6 * r) ≤ (8 * r + 1) * L.card * 3 ^ (6 * r) :=
          Nat.mul_le_mul_right _ hcent
      _ ≤ (8 * r + 1) * (C.card * N) * 3 ^ (6 * r) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hLC)
      _ = (8 * r + 1) * C.card * (3 ^ (6 * r) * N) := by ring
      _ ≤ (8 * r + 1) * C.card * 4 ^ (8 * r) := Nat.mul_le_mul_left _ hsc
  have p1 : 4 ^ (4 * r) = 256 ^ r := by rw [pow_mul]; norm_num
  have p2 : 3 ^ (6 * r) = 729 ^ r := by rw [pow_mul]; norm_num
  have p3 : 4 ^ (8 * r) = 65536 ^ r := by rw [pow_mul]; norm_num
  rw [p1, p2, p3] at hA
  have hpos : 0 < (8 * r + 1) * 65536 ^ r := by positivity
  have hB : (8 * r + 1) * C.card * 65536 ^ r < (8 * r + 1) * 2 ^ r * 65536 ^ r := by
    have := Nat.mul_lt_mul_of_pos_left hlt hpos
    calc (8 * r + 1) * C.card * 65536 ^ r = (8 * r + 1) * 65536 ^ r * C.card := by ring
      _ < (8 * r + 1) * 65536 ^ r * 2 ^ r := this
      _ = (8 * r + 1) * 2 ^ r * 65536 ^ r := by ring
  have e5 : (8 * r + 1) * 2 ^ r * 65536 ^ r = ((8 * r + 1) * 512 ^ r) * 256 ^ r := by
    rw [mul_assoc, ← mul_pow, mul_assoc, ← mul_pow]; norm_num
  have hC2 : ((8 * r + 1) * 512 ^ r) * 256 ^ r ≤ 729 ^ r * 256 ^ r := Nat.mul_le_mul_right _ hnum
  have := hA.trans_lt (hB.trans_le (e5 ▸ hC2))
  rw [mul_comm] at this
  exact lt_irrefl _ this
