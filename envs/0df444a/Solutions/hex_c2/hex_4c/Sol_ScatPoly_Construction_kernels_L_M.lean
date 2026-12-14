-- Prove2me | solution 1 for ScatPoly.Construction.kernels_L_M
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:10:00.973567+00:00
-- url     : https://prove2.me/submissions/c3f6bf2a-7602-4b3f-8eb3-d14a1f6b982d

import Mathlib
import Definitions.hex_aa.hex_80.Def_ScatCaps_LinearSets_Model
import Definitions.hex_44.hex_1b.Def_ScatPoly_Construction_Model

open ScatPoly.Construction

namespace P2M_c24c9f7a

open Polynomial

/-- A nonzero `d` gives a polynomial `d X^Q - X` of degree `Q`, hence at most `Q` roots. -/
lemma card_le (F : Type*) [Field F] [Fintype F] [DecidableEq F] (Q : ℕ) (hQ : 2 ≤ Q) (d : F)
    (hd : d ≠ 0) :
    (Finset.univ.filter (fun x : F => x = d * x ^ Q)).card ≤ Q := by
  set P : F[X] := C d * X ^ Q - X with hP
  have hdeg : P.natDegree = Q := by
    rw [hP, natDegree_sub_eq_left_of_natDegree_lt] <;> rw [natDegree_C_mul_X_pow Q d hd]
    rw [natDegree_X]; omega
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  calc (Finset.univ.filter (fun x : F => x = d * x ^ Q)).card ≤ P.natDegree := by
        apply card_le_degree_of_subset_roots
        intro x hx
        rw [Finset.mem_val, Finset.mem_filter] at hx
        rw [mem_roots hP0, IsRoot.def, hP]
        simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
        rw [← hx.2, sub_self]
    _ = Q := hdeg

/-- If `c^(Q+1) = 1` in a field of order `Q^2` (odd characteristic, `Q` a power of the
characteristic), then `x = c x^Q` has exactly `Q` solutions. -/
lemma card_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F] (p n : ℕ) [Fact p.Prime]
    [CharP F p] (Q : ℕ) (hQn : Q = p ^ n) (hQ : 2 ≤ Q) (hcard : Fintype.card F = Q * Q)
    (h2 : (2 : F) ≠ 0) (c : F) (hc : c ^ (Q + 1) = 1) :
    (Finset.univ.filter (fun x : F => x = c * x ^ Q)).card = Q := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hc
    exact zero_ne_one hc
  have hfrob : ∀ y : F, y ^ (Q * Q) = y := fun y => by
    rw [← hcard]; exact FiniteField.pow_card y
  have hadd : ∀ u v : F, (u + v) ^ Q = u ^ Q + v ^ Q := fun u v => by
    rw [hQn]; exact add_pow_char_pow u v p n
  have hsub : ∀ u v : F, (u - v) ^ Q = u ^ Q - v ^ Q := fun u v => by
    rw [hQn]; exact sub_pow_char_pow (p := p) u v n
  set A := Finset.univ.filter (fun x : F => x = c * x ^ Q) with hA
  set B := Finset.univ.filter (fun x : F => x = -c * x ^ Q) with hB
  have hAle : A.card ≤ Q := card_le F Q hQ c hc0
  have hBle : B.card ≤ Q := card_le F Q hQ (-c) (neg_ne_zero.mpr hc0)
  have hinj : Fintype.card F ≤ A.card * B.card := by
    rw [← Finset.card_product, ← Finset.card_univ]
    apply Finset.card_le_card_of_injOn (fun y => (y + c * y ^ Q, y - c * y ^ Q))
    · intro y _
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, hA, hB, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rw [hadd, mul_pow, ← pow_mul, hfrob]
        linear_combination (-y) * hc
      · rw [hsub, mul_pow, ← pow_mul, hfrob]
        linear_combination (-y) * hc
    · intro y1 _ y2 _ hy
      simp only [Prod.mk.injEq] at hy
      have : (2 : F) * y1 = 2 * y2 := by linear_combination hy.1 + hy.2
      exact mul_left_cancel₀ h2 this
  have hAB : A.card * B.card = Q * Q := by
    apply le_antisymm (Nat.mul_le_mul hAle hBle)
    rw [← hcard]; exact hinj
  by_contra hne
  have hlt : A.card < Q := lt_of_le_of_ne hAle hne
  have : A.card * B.card < Q * Q := by
    calc A.card * B.card ≤ A.card * Q := Nat.mul_le_mul_left _ hBle
      _ < Q * Q := Nat.mul_lt_mul_of_pos_right hlt (by omega)
  omega

lemma natCard_eq (F : Type*) [Field F] [Fintype F] (p n : ℕ) [Fact p.Prime]
    [CharP F p] (Q : ℕ) (hQn : Q = p ^ n) (hQ : 2 ≤ Q) (hcard : Fintype.card F = Q * Q)
    (h2 : (2 : F) ≠ 0) (c : F) (hc : c ^ (Q + 1) = 1) :
    Nat.card {x : F | x = c * x ^ Q} = Q := by
  classical
  rw [Nat.card_eq_card_toFinset, Set.toFinset_ofPred]
  exact card_eq F p n Q hQn hQ hcard h2 c hc

lemma isFqSubspace_aux (F : Type*) [Field F] [Fintype F] (p r t : ℕ) [Fact p.Prime] [CharP F p]
    (S : Set F) (c : F) (hS : ∀ x, x ∈ S ↔ x - c * x ^ p ^ (r * t) = 0) :
    ScatCaps.LinearSets.IsFqSubspace (ScatCaps.LinearSets.subfieldOf F p r t) S := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hS, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]; ring
  · intro u v hu hv
    rw [hS] at hu hv ⊢
    rw [add_pow_char_pow]
    linear_combination hu + hv
  · intro a u hu
    rw [hS] at hu ⊢
    have ha : (a : F) ^ p ^ (r * t) = a := a.2
    rw [smul_eq_mul, mul_pow, ha]
    linear_combination (a : F) * hu

end P2M_c24c9f7a

open ScatCaps.LinearSets in
theorem solution (F : Type*) [Field F] [Fintype F] (p r t q : ℕ) [Fact p.Prime] [CharP F p]
    (hp : Odd p) (hr : 0 < r) (hq : q = p ^ r) (ht : 3 ≤ t)
    (hcard : Fintype.card F = q ^ (2 * t))
    (h : F) (hh : h ^ (q ^ t + 1) = -1) :
    (∀ x : F, Lmap q t h x = 0 ↔ x - h ^ q ^ (2 * t - 1) / h ^ q ^ t * x ^ q ^ t = 0) ∧
    (∀ x : F, Mmap q t h x = 0 ↔ x + h ^ q ^ (t + 1) / h ^ q ^ t * x ^ q ^ t = 0) ∧
    IsFqSubspace (subfieldOf F p r t) {x : F | Lmap q t h x = 0} ∧
    HasRank (subfieldOf F p r t) {x : F | Lmap q t h x = 0} 1 ∧
    IsFqSubspace (subfieldOf F p r t) {x : F | Mmap q t h x = 0} ∧
    HasRank (subfieldOf F p r t) {x : F | Mmap q t h x = 0} 1 := by
  classical
  have hpp : p.Prime := Fact.out
  have hq1 : 1 < q := by rw [hq]; exact Nat.one_lt_pow hr.ne' hpp.one_lt
  have hqodd : Odd q := by rw [hq]; exact hp.pow
  have hQ2 : 2 ≤ q ^ t := by
    have : q ≤ q ^ t := Nat.le_self_pow (by omega) q
    omega
  have hQn : q ^ t = p ^ (r * t) := by rw [hq, ← pow_mul]
  have hcardQ : Fintype.card F = q ^ t * q ^ t := by rw [hcard, ← pow_add]; ring_nf
  have h2 : (2 : F) ≠ 0 := by
    intro h2
    have h2' : ((2 : ℕ) : F) = 0 := by exact_mod_cast h2
    rw [CharP.cast_eq_zero_iff F p] at h2'
    have hp2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2'
    have hp2' : 2 ≤ p := hpp.two_le
    obtain ⟨k, hk⟩ := hp
    omega
  have hh0 : h ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.succ_ne_zero _)] at hh
    exact one_ne_zero (neg_eq_zero.mp hh.symm)
  have hfix : ∀ x : F, x ^ q ^ (2 * t) = x := fun x => by
    rw [← hcard]; exact FiniteField.pow_card x
  have hcomp : ∀ (x : F) (a b k : ℕ), a + b = 2 * t + k → (x ^ q ^ a) ^ q ^ b = x ^ q ^ k := by
    intro x a b k hab
    rw [← pow_mul, ← pow_add, hab, pow_add, pow_mul x, hfix]
  have hsubk : ∀ (k : ℕ) (u v : F), (u - v) ^ q ^ k = u ^ q ^ k - v ^ q ^ k := by
    intro k u v; rw [hq, ← pow_mul]; exact sub_pow_char_pow (p := p) u v (r * k)
  have haddk : ∀ (k : ℕ) (u v : F), (u + v) ^ q ^ k = u ^ q ^ k + v ^ q ^ k := by
    intro k u v; rw [hq, ← pow_mul]; exact add_pow_char_pow u v p (r * k)
  have hpw : ∀ k : ℕ, (h ^ q ^ k) ^ (q ^ t + 1) = -1 := fun k => by
    rw [← pow_mul, mul_comm, pow_mul, hh, Odd.neg_one_pow (hqodd.pow)]
  -- Part 1
  have part1 : ∀ x : F, Lmap q t h x = 0 ↔
      x - h ^ q ^ (2 * t - 1) / h ^ q ^ t * x ^ q ^ t = 0 := by
    intro x
    have e1 : (x ^ q) ^ q ^ (2 * t - 1) = x := by
      have := hcomp x 1 (2 * t - 1) 0 (by omega)
      rwa [pow_one, pow_zero, pow_one] at this
    have key : (Lmap q t h x) ^ q ^ (2 * t - 1) =
        x - h ^ q ^ (2 * t - 1) / h ^ q ^ t * x ^ q ^ t := by
      unfold Lmap
      rw [hsubk, mul_pow, div_pow, e1, hcomp x (t + 1) (2 * t - 1) t (by omega),
        hcomp h (t + 1) (2 * t - 1) t (by omega)]
    rw [← key, pow_eq_zero_iff]
    exact (pow_pos (by omega) _).ne'
  -- Part 2
  have part2 : ∀ x : F, Mmap q t h x = 0 ↔
      x + h ^ q ^ (t + 1) / h ^ q ^ t * x ^ q ^ t = 0 := by
    intro x
    have e1 : (x ^ q ^ (t - 1)) ^ q ^ (t + 1) = x := by
      have := hcomp x (t - 1) (t + 1) 0 (by omega)
      rwa [pow_zero, pow_one] at this
    have key : (Mmap q t h x) ^ q ^ (t + 1) =
        x + h ^ q ^ (t + 1) / h ^ q ^ t * x ^ q ^ t := by
      unfold Mmap
      rw [haddk, mul_pow, div_pow, e1, hcomp x (2 * t - 1) (t + 1) t (by omega),
        hcomp h (2 * t - 1) (t + 1) t (by omega)]
    rw [← key, pow_eq_zero_iff]
    exact (pow_pos (by omega) _).ne'
  -- the constants
  set cL : F := h ^ q ^ (2 * t - 1) / h ^ q ^ t with hcL
  set cM : F := -(h ^ q ^ (t + 1) / h ^ q ^ t) with hcM
  have hcL1 : cL ^ (q ^ t + 1) = 1 := by
    rw [hcL, div_pow, hpw, hpw, div_self (neg_ne_zero.mpr one_ne_zero)]
  have hcM1 : cM ^ (q ^ t + 1) = 1 := by
    rw [hcM, Even.neg_pow (hqodd.pow.add_one), div_pow, hpw, hpw,
      div_self (neg_ne_zero.mpr one_ne_zero)]
  have hLset : ∀ x : F, x ∈ {x : F | Lmap q t h x = 0} ↔ x - cL * x ^ p ^ (r * t) = 0 := by
    intro x
    rw [← hQn]
    show Lmap q t h x = 0 ↔ _
    rw [part1]
  have hMset : ∀ x : F, x ∈ {x : F | Mmap q t h x = 0} ↔ x - cM * x ^ p ^ (r * t) = 0 := by
    intro x
    rw [← hQn]
    show Mmap q t h x = 0 ↔ _
    rw [part2, hcM]
    constructor <;> intro hx <;> linear_combination hx
  have hcardSub : Nat.card (subfieldOf F p r t) = q ^ t := by
    have : Nat.card (subfieldOf F p r t) = Nat.card {x : F | x = 1 * x ^ (q ^ t)} := by
      apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      intro x
      rw [Set.mem_ofPred_eq, one_mul, hQn]
      exact ⟨fun hx => hx.symm, fun hx => hx.symm⟩
    rw [this]
    exact P2M_c24c9f7a.natCard_eq F p (r * t) (q ^ t) hQn hQ2 hcardQ h2 1 (one_pow _)
  have hcardL : Nat.card {x : F | Lmap q t h x = 0} = q ^ t := by
    have : Nat.card {x : F | Lmap q t h x = 0} = Nat.card {x : F | x = cL * x ^ (q ^ t)} := by
      apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      intro x
      rw [hLset, Set.mem_ofPred_eq, hQn, sub_eq_zero]
    rw [this]
    exact P2M_c24c9f7a.natCard_eq F p (r * t) (q ^ t) hQn hQ2 hcardQ h2 cL hcL1
  have hcardM : Nat.card {x : F | Mmap q t h x = 0} = q ^ t := by
    have : Nat.card {x : F | Mmap q t h x = 0} = Nat.card {x : F | x = cM * x ^ (q ^ t)} := by
      apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      intro x
      rw [hMset, Set.mem_ofPred_eq, hQn, sub_eq_zero]
    rw [this]
    exact P2M_c24c9f7a.natCard_eq F p (r * t) (q ^ t) hQn hQ2 hcardQ h2 cM hcM1
  refine ⟨part1, part2, ?_, ?_, ?_, ?_⟩
  · exact P2M_c24c9f7a.isFqSubspace_aux F p r t _ cL hLset
  · unfold HasRank
    rw [hcardL, hcardSub, pow_one]
  · exact P2M_c24c9f7a.isFqSubspace_aux F p r t _ cM hMset
  · unfold HasRank
    rw [hcardM, hcardSub, pow_one]
