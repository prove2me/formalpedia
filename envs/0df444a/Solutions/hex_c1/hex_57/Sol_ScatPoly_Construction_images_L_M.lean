-- Prove2me | solution 1 for ScatPoly.Construction.images_L_M
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:16:05.141483+00:00
-- url     : https://prove2.me/submissions/e2c6bc85-fa90-4ada-bf4e-2240ef00af16

import Mathlib
import Definitions.hex_aa.hex_80.Def_ScatCaps_LinearSets_Model
import Definitions.hex_44.hex_1b.Def_ScatPoly_Construction_Model

open ScatPoly.Construction

namespace P2M_c15709b7

open ScatCaps.LinearSets

theorem roots_ncard_le {F : Type*} [Field F] [Fintype F] (N : ℕ) (hN : 2 ≤ N) (a b : F)
    (ha : a ≠ 0) (S : Set F) (hS : ∀ y ∈ S, a * y ^ N + b * y = 0) : S.ncard ≤ N := by
  classical
  set P : Polynomial F := Polynomial.C a * Polynomial.X ^ N + Polynomial.C b * Polynomial.X
    with hP
  have hdeg : P.natDegree = N := by
    rw [hP, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X_pow N a ha
    · rw [Polynomial.natDegree_C_mul_X_pow N a ha]
      calc (Polynomial.C b * Polynomial.X).natDegree ≤ (Polynomial.X : Polynomial F).natDegree :=
            Polynomial.natDegree_C_mul_le b _
        _ ≤ 1 := Polynomial.natDegree_X_le
        _ < N := by omega
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hsub : S ⊆ ↑(Finset.univ.filter (fun y : F => a * y ^ N + b * y = 0)) := by
    intro y hy
    simp [hS y hy]
  refine le_trans (Set.ncard_le_ncard hsub) ?_
  rw [Set.ncard_coe_finset]
  calc _ ≤ P.natDegree := Polynomial.card_le_degree_of_subset_roots ?_
    _ = N := hdeg
  intro y hy
  rw [Finset.mem_val, Finset.mem_filter] at hy
  rw [Polynomial.mem_roots hP0, Polynomial.IsRoot, hP]
  simpa using hy.2

theorem main_count {F : Type*} [Field F] [Fintype F] (f : F → F)
    (hf : ∀ x y, f (x + y) = f x + f y) (S : Set F) (N : ℕ) (hF : Nat.card F = N * N)
    (hsub : Set.range f ⊆ S) (hS : S.ncard ≤ N) (hK : {x | f x = 0}.ncard ≤ N) :
    Set.range f = S ∧ (Set.range f).ncard = N ∧ {x | f x = 0}.ncard = N := by
  let φ : F →+ F := AddMonoidHom.mk' f hf
  have hmul : {x | f x = 0}.ncard * (Set.range f).ncard = Nat.card F := by
    have h1 := AddSubgroup.card_mul_index φ.ker
    rw [AddSubgroup.index_ker] at h1
    have e1 : Nat.card ↥φ.ker = {x | f x = 0}.ncard := by
      rw [← Nat.card_coe_set_eq]
      exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => by simp [φ, AddMonoidHom.mem_ker]))
    have e2 : Nat.card ↥φ.range = (Set.range f).ncard := by
      rw [← Nat.card_coe_set_eq]
      exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => by simp [φ, AddMonoidHom.mem_range]))
    rw [e1, e2] at h1
    exact h1
  rw [hF] at hmul
  have hR : (Set.range f).ncard ≤ N := le_trans (Set.ncard_le_ncard hsub) hS
  have hRN : N ≤ (Set.range f).ncard := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · omega
    · have : N * N ≤ (Set.range f).ncard * N := by
        rw [← hmul, mul_comm]
        exact Nat.mul_le_mul_left _ hK
      exact Nat.le_of_mul_le_mul_right this hpos
  have hKN : N ≤ {x | f x = 0}.ncard := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · omega
    · have : N * N ≤ {x | f x = 0}.ncard * N := by
        rw [← hmul]
        exact Nat.mul_le_mul_left _ hR
      exact Nat.le_of_mul_le_mul_right this hpos
  refine ⟨Set.eq_of_subset_of_ncard_le hsub (by omega), by omega, by omega⟩

theorem kernel_subspace {F : Type*} [Field F] (Fq : Subfield F) (N : ℕ) (hN : N ≠ 0)
    (hadd : ∀ u v : F, (u + v) ^ N = u ^ N + v ^ N) (hfix : ∀ a : Fq, (a : F) ^ N = a) (b : F) :
    IsFqSubspace Fq {z : F | z ^ N + b * z = 0} := by
  refine ⟨?_, ?_, ?_⟩
  · simp [zero_pow hN]
  · intro u v hu hv
    simp only [Set.mem_ofPred_eq] at hu hv ⊢
    rw [hadd]
    linear_combination hu + hv
  · intro a u hu
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at hu ⊢
    rw [mul_pow, hfix a]
    linear_combination (a : F) * hu

end P2M_c15709b7

open ScatCaps.LinearSets in
theorem solution (F : Type*) [Field F] [Fintype F] (p r t q : ℕ) [Fact p.Prime] [CharP F p]
    (hp : Odd p) (hr : 0 < r) (hq : q = p ^ r) (ht : 3 ≤ t)
    (hcard : Fintype.card F = q ^ (2 * t))
    (h : F) (hh : h ^ (q ^ t + 1) = -1) :
    Set.range (Lmap q t h) = {z : F | z ^ q ^ t + h ^ q ^ t / h ^ q * z = 0} ∧
    Set.range (Mmap q t h) = {z : F | z ^ q ^ t - h ^ q ^ t / h ^ q ^ (t - 1) * z = 0} ∧
    IsFqSubspace (subfieldOf F p r t) (Set.range (Lmap q t h)) ∧
    HasRank (subfieldOf F p r t) (Set.range (Lmap q t h)) 1 ∧
    IsFqSubspace (subfieldOf F p r t) (Set.range (Mmap q t h)) ∧
    HasRank (subfieldOf F p r t) (Set.range (Mmap q t h)) 1 := by
  classical
  have hp2 : p.Prime := Fact.out
  have hq1 : 1 < q := by rw [hq]; exact Nat.one_lt_pow (by omega) hp2.one_lt
  have hqodd : Odd q := by rw [hq]; exact hp.pow
  have hN2 : 2 ≤ q ^ t := by
    have : q ≤ q ^ t := Nat.le_self_pow (by omega) q
    omega
  have hNne : q ^ t ≠ 0 := by omega
  have hpow2t : ∀ x : F, x ^ q ^ (2 * t) = x := fun x => by
    rw [← hcard]; exact FiniteField.pow_card x
  have hh0 : h ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.succ_ne_zero _)] at hh
    exact one_ne_zero (neg_eq_zero.mp hh.symm)
  have hhH : h * h ^ q ^ t = -1 := by rw [← hh]; ring
  have frob_add : ∀ k (x y : F), (x + y) ^ q ^ k = x ^ q ^ k + y ^ q ^ k := by
    intro k x y; rw [hq, ← pow_mul, add_pow_char_pow]
  have frob_sub : ∀ k (x y : F), (x - y) ^ q ^ k = x ^ q ^ k - y ^ q ^ k := by
    intro k x y; rw [hq, ← pow_mul, sub_pow_char_pow]
  have frob_neg1 : ∀ k, (-1 : F) ^ q ^ k = -1 := fun k => (hqodd.pow).neg_one_pow
  have frob_inj : ∀ k, Function.Injective (fun x : F => x ^ q ^ k) := by
    intro k x y hxy
    apply iterateFrobenius_inj F p (r * k)
    simp only [iterateFrobenius_def]
    rw [pow_mul, ← hq]
    exact hxy
  have hx_pow : ∀ (y : F) (i j : ℕ), (y ^ q ^ i) ^ q ^ j = y ^ q ^ (i + j) := by
    intro y i j; rw [← pow_mul, ← pow_add]
  have hred : ∀ (y : F) (i : ℕ), y ^ q ^ (2 * t + i) = y ^ q ^ i := by
    intro y i; rw [pow_add, pow_mul, hpow2t]
  have hNN : Nat.card F = q ^ t * q ^ t := by
    rw [Nat.card_eq_fintype_card, hcard, ← pow_add, two_mul]
  have hfix : ∀ a : subfieldOf F p r t, (a : F) ^ q ^ t = a := by
    intro a
    have := a.2
    simp only [subfieldOf, RingHom.mem_eqLocusField, iterateFrobenius_def,
      RingHom.id_apply] at this
    rw [hq, ← pow_mul]
    exact this
  -- the map L
  have hv : h ^ q ^ (t + 1) ≠ 0 := pow_ne_zero _ hh0
  have hx1 : ∀ x : F, (x ^ q) ^ q ^ t = x ^ q ^ (t + 1) := by
    intro x; rw [← pow_mul, ← pow_succ']
  have hx2 : ∀ x : F, (x ^ q ^ (t + 1)) ^ q ^ t = x ^ q := by
    intro x; rw [hx_pow, show t + 1 + t = 2 * t + 1 by ring, hred, pow_one]
  have hprodL : h ^ q * h ^ q ^ (t + 1) = -1 := by
    rw [show h ^ q ^ (t + 1) = (h ^ q ^ t) ^ q by rw [← pow_mul, ← pow_succ], ← mul_pow, hhH]
    exact hqodd.neg_one_pow
  have keyL_c : h ^ q ^ t / h ^ q * (h / h ^ q ^ (t + 1)) = 1 := by
    rw [div_mul_div_comm, mul_comm (h ^ q ^ t) h, hhH, hprodL]; norm_num
  have keyL : ∀ x : F, (Lmap q t h x) ^ q ^ t + h ^ q ^ t / h ^ q * Lmap q t h x = 0 := by
    intro x
    simp only [Lmap]
    rw [frob_sub, mul_pow, div_pow, hx1 x, hx2 x, hx2 h]
    linear_combination (-(x ^ q ^ (t + 1))) * keyL_c
  have addL : ∀ x y, Lmap q t h (x + y) = Lmap q t h x + Lmap q t h y := by
    intro x y
    simp only [Lmap]
    have e := frob_add 1 x y
    rw [pow_one] at e
    rw [e, frob_add (t + 1)]
    ring
  have subL : Set.range (Lmap q t h) ⊆ {z : F | z ^ q ^ t + h ^ q ^ t / h ^ q * z = 0} := by
    rintro _ ⟨x, rfl⟩; exact keyL x
  have ncardSL : {z : F | z ^ q ^ t + h ^ q ^ t / h ^ q * z = 0}.ncard ≤ q ^ t :=
    P2M_c15709b7.roots_ncard_le (q ^ t) hN2 1 (h ^ q ^ t / h ^ q) one_ne_zero _
      (fun y hy => by rw [one_mul]; exact hy)
  have kerL : {x : F | Lmap q t h x = 0}.ncard ≤ q ^ t := by
    rw [← Set.ncard_image_of_injective _ (frob_inj 1)]
    apply P2M_c15709b7.roots_ncard_le (q ^ t) hN2 (-(h / h ^ q ^ (t + 1))) 1
      (neg_ne_zero.mpr (div_ne_zero hh0 hv))
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_ofPred_eq, Lmap] at hx
    show -(h / h ^ q ^ (t + 1)) * (x ^ q ^ 1) ^ q ^ t + 1 * x ^ q ^ 1 = 0
    rw [pow_one, hx1 x]
    linear_combination hx
  obtain ⟨hL1, hL2, -⟩ := P2M_c15709b7.main_count (Lmap q t h) addL _ (q ^ t) hNN subL ncardSL kerL
  -- the map M
  obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have e1 : t - 1 = s := by omega
  have e2 : 2 * t - 1 = 2 * s + 1 := by omega
  have hMdef : ∀ x, Mmap q t h x = x ^ q ^ s + h / h ^ q ^ (2 * s + 1) * x ^ q ^ (2 * s + 1) := by
    intro x; simp only [Mmap, e1, e2]
  have hw : h ^ q ^ (2 * s + 1) ≠ 0 := pow_ne_zero _ hh0
  have hy1 : ∀ x : F, (x ^ q ^ s) ^ q ^ t = x ^ q ^ (2 * s + 1) := by
    intro x; rw [hx_pow, show s + t = 2 * s + 1 by omega]
  have hy2 : ∀ x : F, (x ^ q ^ (2 * s + 1)) ^ q ^ t = x ^ q ^ s := by
    intro x; rw [hx_pow, show 2 * s + 1 + t = 2 * t + s by omega, hred]
  have hprodM : h ^ q ^ s * h ^ q ^ (2 * s + 1) = -1 := by
    rw [show h ^ q ^ (2 * s + 1) = (h ^ q ^ t) ^ q ^ s by
      rw [hx_pow, show t + s = 2 * s + 1 by omega], ← mul_pow, hhH]
    exact frob_neg1 s
  have keyM_c : h ^ q ^ t / h ^ q ^ s * (h / h ^ q ^ (2 * s + 1)) = 1 := by
    rw [div_mul_div_comm, mul_comm (h ^ q ^ t) h, hhH, hprodM]; norm_num
  have keyM : ∀ x : F, (Mmap q t h x) ^ q ^ t - h ^ q ^ t / h ^ q ^ s * Mmap q t h x = 0 := by
    intro x
    rw [hMdef, frob_add, mul_pow, div_pow, hy1 x, hy2 x, hy2 h]
    linear_combination (-(x ^ q ^ (2 * s + 1))) * keyM_c
  have addM : ∀ x y, Mmap q t h (x + y) = Mmap q t h x + Mmap q t h y := by
    intro x y
    rw [hMdef, hMdef, hMdef, frob_add, frob_add]
    ring
  have subM : Set.range (Mmap q t h) ⊆
      {z : F | z ^ q ^ t - h ^ q ^ t / h ^ q ^ s * z = 0} := by
    rintro _ ⟨x, rfl⟩; exact keyM x
  have ncardSM : {z : F | z ^ q ^ t - h ^ q ^ t / h ^ q ^ s * z = 0}.ncard ≤ q ^ t :=
    P2M_c15709b7.roots_ncard_le (q ^ t) hN2 1 (-(h ^ q ^ t / h ^ q ^ s)) one_ne_zero _
      (fun y hy => by simp only [Set.mem_ofPred_eq] at hy; linear_combination hy)
  have kerM : {x : F | Mmap q t h x = 0}.ncard ≤ q ^ t := by
    rw [← Set.ncard_image_of_injective _ (frob_inj s)]
    apply P2M_c15709b7.roots_ncard_le (q ^ t) hN2 (h / h ^ q ^ (2 * s + 1)) 1
      (div_ne_zero hh0 hw)
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_ofPred_eq, hMdef] at hx
    show h / h ^ q ^ (2 * s + 1) * (x ^ q ^ s) ^ q ^ t + 1 * x ^ q ^ s = 0
    rw [hy1 x]
    linear_combination hx
  obtain ⟨hM1, hM2, -⟩ := P2M_c15709b7.main_count (Mmap q t h) addM _ (q ^ t) hNN subM ncardSM kerM
  -- the subfield
  have addF : ∀ x y : F, (fun x => x ^ q ^ t - x) (x + y) =
      (fun x => x ^ q ^ t - x) x + (fun x => x ^ q ^ t - x) y := by
    intro x y; simp only [frob_add]; ring
  have subF : Set.range (fun x : F => x ^ q ^ t - x) ⊆ {y : F | y ^ q ^ t + y = 0} := by
    rintro _ ⟨x, rfl⟩
    simp only [Set.mem_ofPred_eq]
    rw [frob_sub, hx_pow, ← two_mul, hpow2t]
    ring
  have ncardSF : {y : F | y ^ q ^ t + y = 0}.ncard ≤ q ^ t :=
    P2M_c15709b7.roots_ncard_le (q ^ t) hN2 1 1 one_ne_zero _
      (fun y hy => by simp only [Set.mem_ofPred_eq] at hy; linear_combination hy)
  have kerF : {x : F | (fun x => x ^ q ^ t - x) x = 0}.ncard ≤ q ^ t :=
    P2M_c15709b7.roots_ncard_le (q ^ t) hN2 1 (-1) one_ne_zero _
      (fun y hy => by simp only [Set.mem_ofPred_eq] at hy; linear_combination hy)
  obtain ⟨-, -, hF3⟩ :=
    P2M_c15709b7.main_count (fun x : F => x ^ q ^ t - x) addF _ (q ^ t) hNN subF ncardSF kerF
  have hFq : Nat.card ↥(subfieldOf F p r t) = q ^ t := by
    have hset : ((subfieldOf F p r t : Subfield F) : Set F) =
        {x : F | (fun x => x ^ q ^ t - x) x = 0} := by
      ext x
      simp only [SetLike.mem_coe, subfieldOf, RingHom.mem_eqLocusField, iterateFrobenius_def,
        RingHom.id_apply, Set.mem_ofPred_eq, sub_eq_zero]
      rw [pow_mul, ← hq]
    rw [← SetLike.coe_sort_coe, hset, Nat.card_coe_set_eq, hF3]
  have hsub_add : ∀ u v : F, (u + v) ^ q ^ t = u ^ q ^ t + v ^ q ^ t := frob_add t
  refine ⟨hL1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hM1, e1]
  · rw [hL1]
    exact P2M_c15709b7.kernel_subspace _ (q ^ t) hNne hsub_add hfix _
  · show Nat.card ↥(Set.range (Lmap q t h)) = Nat.card ↥(subfieldOf F p r t) ^ 1
    rw [Nat.card_coe_set_eq, hL2, hFq, pow_one]
  · rw [hM1]
    have : {z : F | z ^ q ^ t - h ^ q ^ t / h ^ q ^ s * z = 0} =
        {z : F | z ^ q ^ t + (-(h ^ q ^ t / h ^ q ^ s)) * z = 0} := by
      ext z
      simp only [Set.mem_ofPred_eq, neg_mul, ← sub_eq_add_neg]
    rw [this]
    exact P2M_c15709b7.kernel_subspace _ (q ^ t) hNne hsub_add hfix _
  · show Nat.card ↥(Set.range (Mmap q t h)) = Nat.card ↥(subfieldOf F p r t) ^ 1
    rw [Nat.card_coe_set_eq, hM2, hFq, pow_one]

