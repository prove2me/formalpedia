-- Prove2me | solution 1 for DenseProdQSAT.Testing.finite_range_sampling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:39:10.614013+00:00
-- url     : https://prove2.me/submissions/9a3bff8f-3763-4c21-9320-a4b327504c84

import Definitions.hex_b6.hex_7a.Def_DenseProdQSAT_Testing_FiniteRanges
set_option autoImplicit false

open Finset

namespace FRS

/-- Subsets of size `j+1` of `s` containing `x` correspond to subsets of size `j` of `s.erase x`. -/
lemma card_filter_mem_powersetCard {α : Type} [DecidableEq α] (s : Finset α) (x : α)
    (hx : x ∈ s) (j : ℕ) (P : Finset α → Prop) [DecidablePred P] :
    #((powersetCard (j+1) s).filter (fun t => x ∈ t ∧ P t)) =
      #((powersetCard j (s.erase x)).filter (fun t => P (insert x t))) := by
  refine Finset.card_bij' (fun t _ => t.erase x) (fun t _ => insert x t) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [mem_filter, mem_powersetCard] at ht ⊢
    obtain ⟨⟨hts, htc⟩, hxt, hP⟩ := ht
    refine ⟨⟨erase_subset_erase x hts, ?_⟩, by rwa [insert_erase hxt]⟩
    rw [card_erase_of_mem hxt, htc]; rfl
  · intro t ht
    simp only [mem_filter, mem_powersetCard] at ht ⊢
    obtain ⟨⟨hts, htc⟩, hP⟩ := ht
    have hxt : x ∉ t := fun h => by simpa using hts h
    refine ⟨⟨insert_subset hx (hts.trans (erase_subset x s)), ?_⟩, mem_insert_self x t, hP⟩
    rw [card_insert_of_notMem hxt, htc]
  · intro t ht
    simp only [mem_filter] at ht
    exact insert_erase ht.2.1
  · intro t ht
    simp only [mem_filter, mem_powersetCard] at ht
    have hxt : x ∉ t := fun h => by simpa using ht.1.1 h
    exact erase_insert hxt

/-- (A) the number of `m`-subsets containing a fixed point. -/
lemma card_filter_mem_mul {α : Type} [DecidableEq α] (s : Finset α) (x : α) (hx : x ∈ s)
    (m : ℕ) : #((powersetCard m s).filter (fun t => x ∈ t)) * #s = (#s).choose m * m := by
  rcases m with _ | j
  · have : (powersetCard 0 s).filter (fun t => x ∈ t) = ∅ := by
      ext t; simp only [powersetCard_zero, mem_filter, mem_singleton, notMem_empty, iff_false,
        not_and]; rintro rfl; simp
    simp [this]
  · have h := card_filter_mem_powersetCard s x hx j (fun _ => True)
    simp only [and_true, filter_true] at h
    rw [h, card_powersetCard, card_erase_of_mem hx]
    have hs : 1 ≤ #s := card_pos.mpr ⟨x, hx⟩
    obtain ⟨n, hn⟩ : ∃ n, #s = n + 1 := ⟨#s - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel, mul_comm, Nat.add_one_mul_choose_eq]

/-- (B') pairs: the number of `m`-subsets containing two distinct fixed points. -/
lemma card_filter_mem_mem_le {α : Type} [DecidableEq α] (s : Finset α) (x y : α)
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) (m : ℕ) (hm : m ≤ #s) :
    #((powersetCard m s).filter (fun t => x ∈ t ∧ y ∈ t)) * #s ^ 2 ≤ (#s).choose m * m ^ 2 := by
  rcases m with _ | _ | j
  · have : (powersetCard 0 s).filter (fun t => x ∈ t ∧ y ∈ t) = ∅ := by
      ext t; simp only [powersetCard_zero, mem_filter, mem_singleton, notMem_empty, iff_false,
        not_and]; rintro rfl; simp
    simp [this]
  · have : (powersetCard 1 s).filter (fun t => x ∈ t ∧ y ∈ t) = ∅ := by
      ext t
      simp only [mem_filter, mem_powersetCard, notMem_empty, iff_false, not_and]
      intro hc hxt hyt
      obtain ⟨a, rfl⟩ := card_eq_one.mp hc.2
      simp at hxt hyt; exact hxy (hxt.trans hyt.symm)
    simp [this]
  · have h1 := card_filter_mem_powersetCard s x hx (j+1) (fun t => y ∈ t)
    have hy' : y ∈ s.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
    have h2 := card_filter_mem_powersetCard (s.erase x) y hy' j (fun _ => True)
    simp only [and_true, filter_true] at h2
    have h3 : (powersetCard (j+1) (s.erase x)).filter (fun t => y ∈ insert x t) =
        (powersetCard (j+1) (s.erase x)).filter (fun t => y ∈ t) := by
      apply filter_congr; intro t _; simp [mem_insert, Ne.symm hxy]
    rw [h1, h3, h2, card_powersetCard, card_erase_of_mem hy', card_erase_of_mem hx]
    obtain ⟨n, hn⟩ : ∃ n, #s = n + 2 := ⟨#s - 2, by omega⟩
    rw [hn]
    have e1 : (n + 1) * n.choose j = (n+1).choose (j+1) * (j+1) := Nat.add_one_mul_choose_eq n j
    have e2 : (n + 2) * (n+1).choose (j+1) = (n+2).choose (j+2) * (j+2) :=
      Nat.add_one_mul_choose_eq (n+1) (j+1)
    simp only [show n + 2 - 1 - 1 = n by omega]
    have hjn : j ≤ n := by omega
    -- c * (n+1) * (n+2) = C * (j+1) * (j+2)
    have key : n.choose j * ((n+1) * (n+2)) = (n+2).choose (j+2) * ((j+1) * (j+2)) := by
      calc n.choose j * ((n+1) * (n+2)) = ((n + 1) * n.choose j) * (n+2) := by ring
        _ = (n+1).choose (j+1) * (j+1) * (n+2) := by rw [e1]
        _ = ((n+2) * (n+1).choose (j+1)) * (j+1) := by ring
        _ = (n+2).choose (j+2) * (j+2) * (j+1) := by rw [e2]
        _ = _ := by ring
    have hpos : 0 < (n + 1) * (j + 2) := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    have hk : (j + 1) * (n + 2) ≤ (j + 2) * (n + 1) := by nlinarith
    calc n.choose j * (n + 2) ^ 2 * ((n + 1) * (j + 2))
        = (n.choose j * ((n+1) * (n+2))) * ((n+2) * (j+2)) := by ring
      _ = (n+2).choose (j+2) * ((j+1) * (j+2)) * ((n+2) * (j+2)) := by rw [key]
      _ = (n+2).choose (j+2) * (j+2) ^ 2 * ((j + 1) * (n + 2)) := by ring
      _ ≤ (n+2).choose (j+2) * (j+2) ^ 2 * ((j + 2) * (n + 1)) := by gcongr
      _ = (n+2).choose (j+2) * (j + 1 + 1) ^ 2 * ((n + 1) * (j + 2)) := by ring


lemma card_inter_eq_sum {α : Type} [DecidableEq α] (t R : Finset α) :
    #(t ∩ R) = ∑ x ∈ R, if x ∈ t then 1 else 0 := by
  rw [← card_filter, filter_mem_eq_inter, inter_comm]

lemma ind_mul_ind {α : Type} [DecidableEq α] (t : Finset α) (x y : α) :
    ((if x ∈ t then 1 else 0 : ℕ) * (if y ∈ t then 1 else 0)) =
      (if x ∈ t ∧ y ∈ t then 1 else 0) := by
  by_cases hx : x ∈ t <;> by_cases hy : y ∈ t <;> simp [hx, hy]

/-- First moment of the hypergeometric count. -/
lemma sum_card_inter_mul {α : Type} [DecidableEq α] (s R : Finset α) (hR : R ⊆ s) (m : ℕ) :
    (∑ t ∈ powersetCard m s, #(t ∩ R)) * #s = #R * ((#s).choose m * m) := by
  simp_rw [card_inter_eq_sum]
  rw [sum_comm, sum_mul]
  have : ∀ x ∈ R, (∑ t ∈ powersetCard m s, if x ∈ t then 1 else 0) * #s =
      (#s).choose m * m := by
    intro x hx
    rw [← card_filter]; exact card_filter_mem_mul s x (hR hx) m
  rw [sum_congr rfl this, sum_const, smul_eq_mul]

/-- Second moment bound of the hypergeometric count. -/
lemma sum_card_inter_sq_mul_le {α : Type} [DecidableEq α] (s R : Finset α) (hR : R ⊆ s)
    (m : ℕ) (hm : m ≤ #s) :
    (∑ t ∈ powersetCard m s, #(t ∩ R) ^ 2) * #s ^ 2 ≤
      #R * (#R * ((#s).choose m * m ^ 2) + (#s).choose m * m * #s) := by
  have hsq : ∀ t, #(t ∩ R) ^ 2 = ∑ x ∈ R, ∑ y ∈ R, (if x ∈ t ∧ y ∈ t then 1 else 0) := by
    intro t
    rw [card_inter_eq_sum, sq, sum_mul_sum]
    simp_rw [ind_mul_ind]
  simp_rw [hsq]
  rw [sum_comm, sum_mul]
  have hb : ∀ x ∈ R, (∑ t ∈ powersetCard m s, ∑ y ∈ R, (if x ∈ t ∧ y ∈ t then 1 else 0)) * #s ^ 2
      ≤ #R * ((#s).choose m * m ^ 2) + (#s).choose m * m * #s := by
    intro x hx
    rw [sum_comm, sum_mul]
    have hb2 : ∀ y ∈ R, (∑ t ∈ powersetCard m s, (if x ∈ t ∧ y ∈ t then 1 else 0)) * #s ^ 2
        ≤ (#s).choose m * m ^ 2 + (if x = y then (#s).choose m * m * #s else 0) := by
      intro y hy
      rw [← card_filter]
      by_cases hxy : x = y
      · subst hxy
        simp only [and_self, if_true]
        have := card_filter_mem_mul s x (hR hx) m
        calc #((powersetCard m s).filter (fun t => x ∈ t)) * #s ^ 2
            = (#((powersetCard m s).filter (fun t => x ∈ t)) * #s) * #s := by ring
          _ = (#s).choose m * m * #s := by rw [this]
          _ ≤ _ := Nat.le_add_left _ _
      · simp only [hxy, if_false, add_zero]
        exact card_filter_mem_mem_le s x y (hR hx) (hR hy) hxy m hm
    refine (sum_le_sum hb2).trans ?_
    rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq, if_pos hx]
  refine (sum_le_sum hb).trans ?_
  rw [sum_const, smul_eq_mul]

/-- Chebyshev's inequality for the hypergeometric distribution. -/
lemma hypergeom_lower_tail {α : Type} [DecidableEq α] (s R : Finset α) (hR : R ⊆ s) (m : ℕ)
    (hm1 : 1 ≤ m) (hm : m ≤ #s) (μ : ℝ) (hμ : μ = (#R : ℝ) * m / #s) (h8 : 8 ≤ μ) :
    2 * #((powersetCard m s).filter (fun t => ((#(t ∩ R) : ℕ) : ℝ) < μ / 2)) ≤
      (#s).choose m := by
  set 𝒮 := powersetCard m s with h𝒮
  have hn : (0 : ℝ) < #s := by exact_mod_cast (show 0 < #s by omega)
  set C : ℝ := ((#s).choose m : ℝ) with hC
  have hcard : (#𝒮 : ℝ) = C := by rw [h𝒮, card_powersetCard]
  have S1 := sum_card_inter_mul s R hR m
  have S2 := sum_card_inter_sq_mul_le s R hR m hm
  have S1r : (∑ t ∈ 𝒮, ((#(t ∩ R) : ℕ) : ℝ)) = C * μ := by
    have : (∑ t ∈ 𝒮, ((#(t ∩ R) : ℕ) : ℝ)) * #s = #R * (C * m) := by
      have := congrArg (fun z : ℕ => (z : ℝ)) S1; push_cast at this; rw [hC]; exact this
    rw [hμ]; field_simp; linarith
  have S2r : (∑ t ∈ 𝒮, ((#(t ∩ R) : ℕ) : ℝ) ^ 2) ≤ C * (μ + μ ^ 2) := by
    have : (∑ t ∈ 𝒮, ((#(t ∩ R) : ℕ) : ℝ) ^ 2) * (#s : ℝ) ^ 2 ≤
        #R * (#R * (C * m ^ 2) + C * m * #s) := by
      have := congrArg (fun z : ℕ => (z : ℝ)) (show _ = _ from rfl) ▸
        (Nat.cast_le (α := ℝ)).mpr S2
      push_cast at this; rw [hC]; exact this
    have ge : C * ((#R : ℝ) * m / #s + ((#R : ℝ) * m / #s) ^ 2) =
        #R * (#R * (C * m ^ 2) + C * m * #s) / (#s : ℝ) ^ 2 := by
      field_simp; ring
    rw [hμ, ge, le_div_iff₀ (by positivity)]; exact this
  have hvar : (∑ t ∈ 𝒮, (((#(t ∩ R) : ℕ) : ℝ) - μ) ^ 2) ≤ C * μ := by
    have : (∑ t ∈ 𝒮, (((#(t ∩ R) : ℕ) : ℝ) - μ) ^ 2) =
        (∑ t ∈ 𝒮, ((#(t ∩ R) : ℕ) : ℝ) ^ 2) - 2 * μ * (∑ t ∈ 𝒮, ((#(t ∩ R) : ℕ) : ℝ))
          + #𝒮 * μ ^ 2 := by
      simp_rw [sub_sq]
      rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sum]
      congr 2; apply sum_congr rfl; intro t _; ring
    rw [this, S1r, hcard]; nlinarith
  set B := 𝒮.filter (fun t => ((#(t ∩ R) : ℕ) : ℝ) < μ / 2)
  have hB : (#B : ℝ) * (μ / 2) ^ 2 ≤ C * μ := by
    calc (#B : ℝ) * (μ / 2) ^ 2 = ∑ t ∈ B, (μ / 2) ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ B, (((#(t ∩ R) : ℕ) : ℝ) - μ) ^ 2 := by
          apply sum_le_sum; intro t ht
          have h1 := (mem_filter.mp ht).2
          have h0 : (0 : ℝ) ≤ ((#(t ∩ R) : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith
      _ ≤ ∑ t ∈ 𝒮, (((#(t ∩ R) : ℕ) : ℝ) - μ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ C * μ := hvar
  have hB' : 2 * (#B : ℝ) ≤ C := by
    have hμ0 : 0 < μ := by linarith
    have : (#B : ℝ) * μ ≤ 4 * C := by nlinarith
    nlinarith
  have : ((2 * #B : ℕ) : ℝ) ≤ ((#s).choose m : ℝ) := by push_cast; rw [← hC]; exact hB'
  exact_mod_cast this

/-- Binomial decay: `2^w * C(2m - w, m) ≤ C(2m, m)`. -/
lemma two_pow_mul_choose_le (m : ℕ) (hm : 1 ≤ m) :
    ∀ w, w ≤ 2 * m → 2 ^ w * (2 * m - w).choose m ≤ (2 * m).choose m := by
  intro w
  induction w with
  | zero => intro _; simp
  | succ w ih =>
    intro hw
    have ih' := ih (by omega)
    obtain ⟨b, hb⟩ : ∃ b, 2 * m - w = b + 1 := ⟨2 * m - w - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have hb2 : 2 * (j + 1) - (w + 1) = b := by omega
    rw [hb2]
    rw [hb] at ih'
    have hstep : 2 * b.choose (j+1) ≤ (b+1).choose (j+1) := by
      rw [Nat.choose_succ_succ']
      have e := Nat.choose_succ_right_eq b j
      have hle : b.choose (j+1) ≤ b.choose j := by
        have : b.choose (j + 1) * (j + 1) ≤ b.choose j * (j + 1) := by
          rw [e]; exact Nat.mul_le_mul_left _ (by omega)
        exact Nat.le_of_mul_le_mul_right this (by omega)
      omega
    calc 2 ^ (w + 1) * b.choose (j + 1) = 2 ^ w * (2 * b.choose (j+1)) := by ring
      _ ≤ 2 ^ w * (b+1).choose (j+1) := Nat.mul_le_mul_left _ hstep
      _ ≤ _ := ih'

lemma descFactorial_mul_pow_le (N b : ℕ) (hb : b ≤ N) :
    ∀ c, (N - b).descFactorial c * N ^ c ≤ N.descFactorial c * (N - b) ^ c := by
  intro c
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    have h2 : (N - b - c) * N ≤ (N - c) * (N - b) := by
      by_cases hcb : c + b ≤ N
      · zify [hb, hcb, (show c ≤ N by omega), (show c ≤ N - b by omega)]
        push_cast [Nat.cast_sub hb]
        nlinarith
      · rw [show N - b - c = 0 by omega]; simp
    calc (N - b - c) * (N - b).descFactorial c * N ^ (c + 1)
        = ((N - b - c) * N) * ((N - b).descFactorial c * N ^ c) := by ring
      _ ≤ ((N - c) * (N - b)) * (N.descFactorial c * (N - b) ^ c) :=
          Nat.mul_le_mul h2 ih
      _ = _ := by ring

/-- Missing a fixed set `B` with a uniform `c`-subset: probability at most `(1 - |B|/|U|)^c`. -/
theorem card_filter_disjoint_div_le {U : Type} [Fintype U] [DecidableEq U] (B : Finset U)
    (c : ℕ) :
    ((#(((univ : Finset U).powersetCard c).filter (fun C => Disjoint C B)) : ℕ) : ℝ) /
        ((#((univ : Finset U).powersetCard c) : ℕ) : ℝ) ≤
      (1 - (#B : ℝ) / Fintype.card U) ^ c := by
  set N := Fintype.card U
  have hbN : #B ≤ N := card_le_univ B
  have hfil : ((univ : Finset U).powersetCard c).filter (fun C => Disjoint C B) = powersetCard c (univ \ B) := by
    ext C; simp [mem_powersetCard, subset_sdiff, and_comm]
  rw [hfil, card_powersetCard, card_powersetCard, card_univ_sdiff B, card_univ]
  have hbase : (0 : ℝ) ≤ 1 - (#B : ℝ) / N := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0]; simp
    · rw [sub_nonneg, div_le_one (by exact_mod_cast hpos)]; exact_mod_cast hbN
  rcases Nat.eq_zero_or_pos (N.choose c) with hC | hC
  · rw [hC]; simp only [Nat.cast_zero, div_zero]; exact pow_nonneg hbase _
  rw [div_le_iff₀ (by exact_mod_cast hC)]
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · have : #B = 0 := by omega
    rw [this, h0]; simp
  have key := descFactorial_mul_pow_le N #B hbN c
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at key
  have key2 : (N - #B).choose c * N ^ c ≤ N.choose c * (N - #B) ^ c := by
    have hf : 0 < c.factorial := Nat.factorial_pos c
    refine Nat.le_of_mul_le_mul_left ?_ hf
    calc c.factorial * ((N - #B).choose c * N ^ c) = c.factorial * (N - #B).choose c * N ^ c := by ring
      _ ≤ c.factorial * N.choose c * (N - #B) ^ c := key
      _ = _ := by ring
  have hNr : (0 : ℝ) < N := by exact_mod_cast hpos
  have key3 : ((N - #B).choose c : ℝ) * (N : ℝ) ^ c ≤ (N.choose c : ℝ) * ((N : ℝ) - #B) ^ c := by
    have := (show (((N - #B).choose c * N ^ c : ℕ) : ℝ) ≤ ((N.choose c * (N - #B) ^ c : ℕ) : ℝ) by
      exact_mod_cast key2)
    push_cast [Nat.cast_sub hbN] at this; exact this
  have : (1 - (#B : ℝ) / N) ^ c = ((N : ℝ) - #B) ^ c / (N : ℝ) ^ c := by
    rw [← div_pow]; congr 1; field_simp
  rw [this, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

end FRS
namespace FRS
open DenseProdQSAT.Testing

lemma card_le_growth {U : Type} [Fintype U] [DecidableEq U] (ℛ : Set (Finset U)) {M : ℕ}
    (z : Fin M → U) (𝒲 : Finset (Finset U))
    (hsub : ∀ W ∈ 𝒲, ∀ u ∈ W, ∃ i, z i = u)
    (hR : ∀ W ∈ 𝒲, ∃ R ∈ ℛ, ∀ i, (z i ∈ W ↔ z i ∈ R)) : #𝒲 ≤ Growth ℛ M := by
  classical
  have h1 : #𝒲 ≤ #(TracePatterns ℛ z) := by
    apply card_le_card_of_injOn (fun W i => decide (z i ∈ W))
    · intro W hW
      obtain ⟨R, hR, h⟩ := hR W hW
      unfold TracePatterns
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨mem_univ _, R, hR, fun i => decide_eq_decide.mpr (h i)⟩
    · intro W1 hW1 W2 hW2 he
      ext u; constructor
      · intro hu
        obtain ⟨i, rfl⟩ := hsub W1 hW1 u hu
        have := congrFun he i; simp only [decide_eq_decide] at this; exact this.mp hu
      · intro hu
        obtain ⟨i, rfl⟩ := hsub W2 hW2 u hu
        have := congrFun he i; simp only [decide_eq_decide] at this; exact this.mpr hu
  refine h1.trans ?_
  unfold Growth
  exact Finset.le_sup (f := fun z => #(TracePatterns ℛ z)) (mem_univ z)

lemma half_pow_le (w : ℕ) (a : ℝ) (h : a ≤ (w : ℝ) / 2) :
    ((1 : ℝ) / 2) ^ w ≤ Real.exp (-a) := by
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (-1 / 2) := by
    have := Real.add_one_le_exp (-1 / 2 : ℝ); linarith
  calc ((1 : ℝ) / 2) ^ w ≤ Real.exp (-1 / 2) ^ w := pow_le_pow_left₀ (by norm_num) h1 w
    _ = Real.exp (w * (-1 / 2)) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)

lemma bound_A {U : Type} [Fintype U] [DecidableEq U] [Nonempty U]
    (ℛ : Set (Finset U)) (α : ℝ) (hα : 0 < α)
    (m : ℕ) (hmU : m ≤ Fintype.card U) (h2 : ¬ 2 * m ≤ Fintype.card U)
    (E : Finset U → Prop) {_ : DecidablePred E}
    (hE : ∀ S, E S → ∃ R ∈ ℛ, α * Fintype.card U ≤ (#R : ℝ) ∧ Disjoint S R) :
    ((#(((univ : Finset U).powersetCard m).filter E) : ℕ) : ℝ) ≤
      2 * Growth ℛ (2 * m) * Real.exp (-α * m / 4) * (Fintype.card U).choose m := by
  classical
  have hNpos : 0 < Fintype.card U := Fintype.card_pos
  have hCpos : 0 < (Fintype.card U).choose m := Nat.choose_pos hmU
  have hCm : ((univ : Finset U).powersetCard m).card = (Fintype.card U).choose m := by
    rw [card_powersetCard, card_univ]
  have hex0 : 0 < Real.exp (-α * m / 4) := Real.exp_pos _
  have hG0 : (0 : ℝ) ≤ Growth ℛ (2 * m) := Nat.cast_nonneg _
  set ℛ'' := (univ : Finset (Finset U)).filter
    (fun R => R ∈ ℛ ∧ α * Fintype.card U ≤ (#R : ℝ))
  have hsub : ((univ : Finset U).powersetCard m).filter E ⊆
      ℛ''.biUnion (fun R => ((univ : Finset U).powersetCard m).filter (fun S => Disjoint S R)) := by
    intro S hS
    rw [mem_filter] at hS
    obtain ⟨R, hR, hRc, hd⟩ := hE S hS.2
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, ℛ'']
    exact ⟨R, ⟨hR, hRc⟩, hS.1, hd⟩
  have hterm : ∀ R ∈ ℛ'', ((#(((univ : Finset U).powersetCard m).filter
      (fun S => Disjoint S R)) : ℕ) : ℝ) ≤
        (Fintype.card U).choose m * Real.exp (-α * m / 4) := by
    intro R hR
    simp only [ℛ'', mem_filter, mem_univ, true_and] at hR
    have h := card_filter_disjoint_div_le R m
    rw [hCm, div_le_iff₀ (by exact_mod_cast hCpos)] at h
    refine h.trans ?_
    have hNr : (0 : ℝ) < Fintype.card U := by exact_mod_cast hNpos
    have hq0 : 0 ≤ 1 - (#R : ℝ) / Fintype.card U := by
      rw [sub_nonneg, div_le_one hNr]; exact_mod_cast card_le_univ R
    have hq : 1 - (#R : ℝ) / Fintype.card U ≤ Real.exp (-α) := by
      have : α ≤ (#R : ℝ) / Fintype.card U := by rw [le_div_iff₀ hNr]; linarith [hR.2]
      have := Real.add_one_le_exp (-α); linarith
    have : (1 - (#R : ℝ) / Fintype.card U) ^ m ≤ Real.exp (-α * m / 4) := by
      calc (1 - (#R : ℝ) / Fintype.card U) ^ m ≤ Real.exp (-α) ^ m := pow_le_pow_left₀ hq0 hq m
        _ = Real.exp (m * (-α)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (-α * m / 4) := by
          apply Real.exp_le_exp.mpr
          have : (0 : ℝ) ≤ α * m := by positivity
          nlinarith
    have hc0 : (0 : ℝ) ≤ (Fintype.card U).choose m := Nat.cast_nonneg _
    nlinarith
  have hR'' : #ℛ'' ≤ Growth ℛ (2 * m) := by
    apply card_le_growth ℛ
      (fun i : Fin (2 * m) => (Fintype.equivFin U).symm ⟨i.val % Fintype.card U,
        Nat.mod_lt _ hNpos⟩)
    · intro W _ u _
      have hlt := (Fintype.equivFin U u).isLt
      refine ⟨⟨(Fintype.equivFin U u).val, by omega⟩, ?_⟩
      simp only [Nat.mod_eq_of_lt hlt, Fin.eta, Equiv.symm_apply_apply]
    · intro W hW
      simp only [ℛ'', mem_filter, mem_univ, true_and] at hW
      exact ⟨W, hW.1, fun _ => Iff.rfl⟩
  have h1 : #(((univ : Finset U).powersetCard m).filter E) ≤
      ∑ R ∈ ℛ'', #(((univ : Finset U).powersetCard m).filter (fun S => Disjoint S R)) :=
    (card_le_card hsub).trans card_biUnion_le
  have h1' : ((#(((univ : Finset U).powersetCard m).filter E) : ℕ) : ℝ) ≤
      ∑ R ∈ ℛ'', ((#(((univ : Finset U).powersetCard m).filter
        (fun S => Disjoint S R)) : ℕ) : ℝ) := by exact_mod_cast h1
  have h3 : ∑ R ∈ ℛ'', ((#(((univ : Finset U).powersetCard m).filter
        (fun S => Disjoint S R)) : ℕ) : ℝ) ≤
      (#ℛ'' : ℝ) * ((Fintype.card U).choose m * Real.exp (-α * m / 4)) := by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hterm
  have h4 : (#ℛ'' : ℝ) ≤ Growth ℛ (2 * m) := by exact_mod_cast hR''
  have hc0 : (0 : ℝ) ≤ (Fintype.card U).choose m := Nat.cast_nonneg _
  have h5 : (#ℛ'' : ℝ) * ((Fintype.card U).choose m * Real.exp (-α * m / 4)) ≤
      Growth ℛ (2 * m) * ((Fintype.card U).choose m * Real.exp (-α * m / 4)) :=
    mul_le_mul_of_nonneg_right h4 (by positivity)
  nlinarith [mul_nonneg hG0 (mul_nonneg hc0 hex0.le)]

lemma bound_B {U : Type} [Fintype U] [DecidableEq U] [Nonempty U]
    (ℛ : Set (Finset U)) (α : ℝ) (hα : 0 < α)
    (m : ℕ) (hm : 1 ≤ m) (h2 : 2 * m ≤ Fintype.card U) (hαm : 8 ≤ α * m)
    (E : Finset U → Prop) {_ : DecidablePred E}
    (hE : ∀ S, E S → ∃ R ∈ ℛ, α * Fintype.card U ≤ (#R : ℝ) ∧ Disjoint S R) :
    ((#(((univ : Finset U).powersetCard m).filter E) : ℕ) : ℝ) ≤
      2 * Growth ℛ (2 * m) * Real.exp (-α * m / 4) * (Fintype.card U).choose m := by
  classical
  set N := Fintype.card U with hN
  set 𝒰 := (univ : Finset U).powersetCard m with h𝒰
  set G := Growth ℛ (2 * m) with hG
  set ex := Real.exp (-α * m / 4) with hex
  have hex0 : 0 < ex := Real.exp_pos _
  have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg _
  set E' : Finset U × Finset U → Prop :=
    fun p => ∃ R ∈ ℛ, Disjoint p.1 R ∧ α * m / 2 ≤ ((#(p.2 ∩ R) : ℕ) : ℝ) with hE'
  set P := (𝒰 ×ˢ 𝒰).filter (fun p => Disjoint p.1 p.2 ∧ E' p) with hPdef
  -- Step 1
  have hP : #P = ∑ S ∈ 𝒰, #(𝒰.filter (fun S' => Disjoint S S' ∧ E' (S, S'))) := by
    rw [hPdef, card_filter, sum_product]
    apply sum_congr rfl; intro S _; rw [card_filter]
  have hS : ∀ S ∈ 𝒰.filter E,
      (N - m).choose m ≤ 2 * #(𝒰.filter (fun S' => Disjoint S S' ∧ E' (S, S'))) := by
    intro S hS
    rw [mem_filter] at hS
    obtain ⟨hS𝒰, hES⟩ := hS
    obtain ⟨R, hR, hRc, hd⟩ := hE S hES
    have hSc : #S = m := (mem_powersetCard.mp hS𝒰).2
    set s' := (univ : Finset U) \ S with hs'def
    have hs' : #s' = N - m := by rw [hs'def, card_univ_sdiff, hSc]
    have hRs' : R ⊆ s' := by
      intro x hx; rw [mem_sdiff]
      exact ⟨mem_univ _, fun hxS => disjoint_left.mp hd hxS hx⟩
    have hm' : m ≤ #s' := by omega
    have hs'pos : (0 : ℝ) < #s' := by exact_mod_cast (show 0 < #s' by omega)
    have hs'N : (#s' : ℝ) ≤ N := by exact_mod_cast card_le_univ s'
    set μ : ℝ := (#R : ℝ) * m / #s' with hμ
    have hαμ : α * m ≤ μ := by
      rw [hμ, le_div_iff₀ hs'pos]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      nlinarith
    have h8 : 8 ≤ μ := le_trans hαm hαμ
    have cheb := hypergeom_lower_tail s' R hRs' m hm hm' μ hμ h8
    have hsplit := card_filter_add_card_filter_not (s := powersetCard m s')
      (fun t => ((#(t ∩ R) : ℕ) : ℝ) < μ / 2)
    have hgood : (powersetCard m s').filter (fun t => ¬ ((#(t ∩ R) : ℕ) : ℝ) < μ / 2) ⊆
        𝒰.filter (fun S' => Disjoint S S' ∧ E' (S, S')) := by
      intro t ht
      rw [mem_filter] at ht ⊢
      obtain ⟨htp, hnot⟩ := ht
      obtain ⟨hts, htc⟩ := mem_powersetCard.mp htp
      refine ⟨mem_powersetCard.mpr ⟨subset_univ _, htc⟩, ?_, R, hR, hd, ?_⟩
      · exact ((subset_sdiff.mp hts).2).symm
      · push Not at hnot; linarith
    have := card_le_card hgood
    rw [card_powersetCard, hs'] at hsplit
    rw [hs'] at cheb
    omega
  have step1 : #(𝒰.filter E) * (N - m).choose m ≤ 2 * #P := by
    calc #(𝒰.filter E) * (N - m).choose m = ∑ S ∈ 𝒰.filter E, (N - m).choose m := by
          rw [sum_const, smul_eq_mul]
      _ ≤ ∑ S ∈ 𝒰.filter E, 2 * #(𝒰.filter (fun S' => Disjoint S S' ∧ E' (S, S'))) :=
          sum_le_sum hS
      _ ≤ ∑ S ∈ 𝒰, 2 * #(𝒰.filter (fun S' => Disjoint S S' ∧ E' (S, S'))) :=
          sum_le_sum_of_subset (filter_subset _ _)
      _ = 2 * #P := by rw [hP, mul_sum]
  -- Step 2
  have hmaps : ((P : Set (Finset U × Finset U))).MapsTo (fun p => p.1 ∪ p.2)
      ((univ : Finset U).powersetCard (2 * m)) := by
    intro p hp
    rw [mem_coe, hPdef, mem_filter, mem_product] at hp
    obtain ⟨⟨h1, h2'⟩, hdisj, _⟩ := hp
    rw [mem_coe, mem_powersetCard]
    refine ⟨subset_univ _, ?_⟩
    rw [card_union_of_disjoint hdisj, (mem_powersetCard.mp h1).2, (mem_powersetCard.mp h2').2]
    ring
  have hfib := card_eq_sum_card_fiberwise hmaps
  have hT : ∀ T ∈ (univ : Finset U).powersetCard (2 * m),
      ((#(P.filter (fun p => p.1 ∪ p.2 = T)) : ℕ) : ℝ) ≤ G * ((2 * m).choose m * ex) := by
    intro T hTm
    have hTc : #T = 2 * m := (mem_powersetCard.mp hTm).2
    set 𝒲 := T.powerset.filter (fun W => α * m / 2 ≤ (#W : ℝ) ∧ ∃ R ∈ ℛ, R ∩ T = W) with h𝒲
    have hincl : P.filter (fun p => p.1 ∪ p.2 = T) ⊆
        𝒲.biUnion (fun W => (powersetCard m (T \ W)).image (fun S => (S, T \ S))) := by
      rintro ⟨S, S'⟩ hp
      rw [mem_filter, hPdef, mem_filter, mem_product] at hp
      obtain ⟨⟨⟨hS1, _⟩, hdisj, R, hR, hdR, hcard⟩, hU⟩ := hp
      simp only at hdisj hdR hcard hU
      rw [mem_biUnion]
      refine ⟨R ∩ T, ?_, ?_⟩
      · rw [h𝒲, mem_filter, mem_powerset]
        refine ⟨inter_subset_right, ?_, R, hR, rfl⟩
        refine le_trans hcard ?_
        have : S' ∩ R ⊆ R ∩ T := by
          intro x hx; rw [mem_inter] at hx ⊢
          exact ⟨hx.2, hU ▸ mem_union_right _ hx.1⟩
        exact_mod_cast card_le_card this
      · rw [mem_image]
        refine ⟨S, ?_, ?_⟩
        · rw [mem_powersetCard]
          refine ⟨?_, (mem_powersetCard.mp hS1).2⟩
          intro x hx
          rw [mem_sdiff, mem_inter]
          exact ⟨hU ▸ mem_union_left _ hx, fun h => disjoint_left.mp hdR hx h.1⟩
        · rw [← hU, union_sdiff_cancel_left hdisj]
    have hcard1 : #(P.filter (fun p => p.1 ∪ p.2 = T)) ≤ ∑ W ∈ 𝒲, (2 * m - #W).choose m := by
      refine (card_le_card hincl).trans (card_biUnion_le.trans (sum_le_sum ?_))
      intro W hW
      have hWT : W ⊆ T := mem_powerset.mp (mem_filter.mp hW).1
      refine card_image_le.trans (le_of_eq ?_)
      rw [card_powersetCard, card_sdiff_of_subset hWT, hTc]
    have hterm : ∀ W ∈ 𝒲, (((2 * m - #W).choose m : ℕ) : ℝ) ≤ (2 * m).choose m * ex := by
      intro W hW
      rw [h𝒲, mem_filter, mem_powerset] at hW
      have hWT := hW.1
      have hw : #W ≤ 2 * m := hTc ▸ card_le_card hWT
      have hdec := two_pow_mul_choose_le m hm #W hw
      have hdec' : (2 : ℝ) ^ #W * ((2 * m - #W).choose m : ℝ) ≤ ((2 * m).choose m : ℝ) := by
        exact_mod_cast hdec
      have hhalf := half_pow_le #W (α * m / 4) (by linarith [hW.2.1])
      have hex' : Real.exp (-(α * m / 4)) = ex := by rw [hex]; ring_nf
      rw [hex'] at hhalf
      have hp : (0 : ℝ) < 2 ^ #W := by positivity
      have : ((2 * m - #W).choose m : ℝ) = (2 : ℝ) ^ #W * ((2 * m - #W).choose m : ℝ) *
          ((1 : ℝ) / 2) ^ #W := by
        rw [mul_comm ((2:ℝ) ^ #W), mul_assoc, ← mul_pow]; norm_num
      rw [this]
      have hC0 : (0 : ℝ) ≤ (2 * m).choose m := Nat.cast_nonneg _
      exact mul_le_mul hdec' hhalf (by positivity) hC0
    have hW : #𝒲 ≤ G := by
      apply card_le_growth ℛ (fun i : Fin (2 * m) => ((T.equivFin).symm (Fin.cast hTc.symm i)).1)
      · intro W hW u hu
        have huT : u ∈ T := mem_powerset.mp (mem_filter.mp hW).1 hu
        refine ⟨Fin.cast hTc (T.equivFin ⟨u, huT⟩), ?_⟩
        simp
      · intro W hW
        rw [h𝒲, mem_filter] at hW
        obtain ⟨_, _, R, hR, hRW⟩ := hW
        refine ⟨R, hR, fun i => ?_⟩
        have hzT := ((T.equivFin).symm (Fin.cast hTc.symm i)).2
        rw [← hRW, mem_inter]
        exact ⟨fun h => h.1, fun h => ⟨h, hzT⟩⟩
    calc ((#(P.filter (fun p => p.1 ∪ p.2 = T)) : ℕ) : ℝ)
        ≤ ∑ W ∈ 𝒲, (((2 * m - #W).choose m : ℕ) : ℝ) := by exact_mod_cast hcard1
      _ ≤ ∑ W ∈ 𝒲, (((2 * m).choose m : ℝ) * ex) := sum_le_sum hterm
      _ = #𝒲 * ((2 * m).choose m * ex) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ G * ((2 * m).choose m * ex) := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast hW); positivity
  have step2 : (#P : ℝ) ≤ N.choose (2 * m) * (G * ((2 * m).choose m * ex)) := by
    rw [hfib]; push_cast
    calc ∑ T ∈ (univ : Finset U).powersetCard (2 * m),
          ((#(P.filter (fun p => p.1 ∪ p.2 = T)) : ℕ) : ℝ)
        ≤ ∑ T ∈ (univ : Finset U).powersetCard (2 * m), (G * ((2 * m).choose m * ex)) :=
          sum_le_sum hT
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ]
  -- Step 3
  have step3 : N.choose (2 * m) * (2 * m).choose m = N.choose m * (N - m).choose m := by
    rw [Nat.choose_mul (show m ≤ 2 * m by omega)]; congr 2; omega
  have step3r : (N.choose (2 * m) : ℝ) * (2 * m).choose m = N.choose m * (N - m).choose m := by
    exact_mod_cast step3
  have hc'pos : (0 : ℝ) < (N - m).choose m := by
    exact_mod_cast Nat.choose_pos (show m ≤ N - m by omega)
  have step1r : ((#(𝒰.filter E) : ℕ) : ℝ) * (N - m).choose m ≤ 2 * #P := by
    exact_mod_cast step1
  have : ((#(𝒰.filter E) : ℕ) : ℝ) * (N - m).choose m ≤
      (2 * G * ex * N.choose m) * (N - m).choose m := by
    calc ((#(𝒰.filter E) : ℕ) : ℝ) * (N - m).choose m ≤ 2 * #P := step1r
      _ ≤ 2 * (N.choose (2 * m) * (G * ((2 * m).choose m * ex))) := by linarith
      _ = 2 * G * ex * ((N.choose (2 * m) : ℝ) * (2 * m).choose m) := by ring
      _ = _ := by rw [step3r]; ring
  exact le_of_mul_le_mul_right this hc'pos

theorem main {U : Type} [Fintype U] [DecidableEq U] [Nonempty U]
    (ℛ : Set (Finset U)) (α : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (m : ℕ) (hm : 1 ≤ m) (hmU : m ≤ Fintype.card U) (hαm : 8 ≤ α * m) :
    SubsetProbability Finset.univ m (fun S => ∃ R ∈ ℛ,
      α * Fintype.card U ≤ (R.card : ℝ) ∧ Disjoint S R) ≤
        2 * Growth ℛ (2 * m) * Real.exp (-α * m / 4) := by
  classical
  unfold SubsetProbability
  rw [card_powersetCard, card_univ]
  have hCpos : 0 < (Fintype.card U).choose m := Nat.choose_pos hmU
  rw [div_le_iff₀ (by exact_mod_cast hCpos)]
  by_cases h2 : 2 * m ≤ Fintype.card U
  · exact bound_B ℛ α hα m hm h2 hαm _ (fun S h => h)
  · exact bound_A ℛ α hα m hmU h2 _ (fun S h => h)

end FRS

open DenseProdQSAT.Testing

theorem solution {U : Type} [Fintype U] [DecidableEq U] [Nonempty U]
    (ℛ : Set (Finset U)) (α : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (m : ℕ) (hm : 1 ≤ m) (hmU : m ≤ Fintype.card U) (hαm : 8 ≤ α * m) :
    SubsetProbability Finset.univ m (fun S => ∃ R ∈ ℛ,
      α * Fintype.card U ≤ (R.card : ℝ) ∧ Disjoint S R) ≤
        2 * Growth ℛ (2 * m) * Real.exp (-α * m / 4) :=
  FRS.main ℛ α hα hα1 m hm hmU hαm
