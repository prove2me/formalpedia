-- Prove2me | solution 1 for OddPermSum.Evaluation.crossed_sum_trace_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:13:38.394163+00:00
-- url     : https://prove2.me/submissions/2ff616cc-78ae-4e8e-9dbd-bbb0f2e99e60

import Definitions.hex_50.hex_2c.Def_OddPermSum_Evaluation_crossedSum
import Definitions.hex_04.hex_ea.Def_OddPermSum_Evaluation_intervalSplits
import Definitions.hex_8f.hex_c7.Def_OddPermSum_Evaluation_dyadicPadding

set_option autoImplicit false
open Finset
namespace OPS
open OddPermSum.Evaluation

noncomputable def uncrossedSum {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) : R :=
  ∑ i, ∑ j, ∑ k, ∑ l, if i < j ∧ l < k then A i k * B k i * A j l * B l j else 0

def nat2 {R : Type*} [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : ℕ → ℕ → R :=
  fun i j => if h : i < n ∧ j < n then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

def trTerm {R : Type*} [CommRing R] (A B : ℕ → ℕ → R) (h a x b y : ℕ) : R :=
  let s := 2 ^ (h - a - 1)
  let t := 2 ^ (h - b - 1)
  ∑ i ∈ range s, ∑ j ∈ range s, ∑ l ∈ range t, ∑ k ∈ range t,
    A (2*x*s + i) ((2*y+1)*t + k) * B ((2*y+1)*t + k) ((2*x+1)*s + j) *
      A ((2*x+1)*s + j) (2*y*t + l) * B (2*y*t + l) (2*x*s + i)

namespace MD

theorem sum4_rev {R I J L K : Type*} [AddCommMonoid R] (si : Finset I) (sj : Finset J) (sl : Finset L) (sk : Finset K) (f : I → J → L → K → R) :
    ∑ i ∈ si, ∑ j ∈ sj, ∑ l ∈ sl, ∑ k ∈ sk, f i j l k = ∑ k ∈ sk, ∑ l ∈ sl, ∑ j ∈ sj, ∑ i ∈ si, f i j l k := by
  calc ∑ i ∈ si, ∑ j ∈ sj, ∑ l ∈ sl, ∑ k ∈ sk, f i j l k
      = ∑ i ∈ si, ∑ j ∈ sj, ∑ k ∈ sk, ∑ l ∈ sl, f i j l k :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i ∈ si, ∑ k ∈ sk, ∑ j ∈ sj, ∑ l ∈ sl, f i j l k := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ k ∈ sk, ∑ i ∈ si, ∑ j ∈ sj, ∑ l ∈ sl, f i j l k := sum_comm
    _ = ∑ k ∈ sk, ∑ i ∈ si, ∑ l ∈ sl, ∑ j ∈ sj, f i j l k :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ k ∈ sk, ∑ l ∈ sl, ∑ i ∈ si, ∑ j ∈ sj, f i j l k := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ k ∈ sk, ∑ l ∈ sl, ∑ j ∈ sj, ∑ i ∈ si, f i j l k :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

theorem uncrossed_aux {R : Type*} [CommRing R] {n : ℕ}
    (A B X U L : Matrix (Fin n) (Fin n) R) (hX : X = fun i k => A i k * B k i)
    (hU : U = fun i j => if i < j then 1 else 0) (hL : L = fun l k => if l < k then 1 else 0) :
    uncrossedSum A B = ∑ j, ∑ l, X j l * (L * (X.transpose * U)) l j := by
  simp only [uncrossedSum, Matrix.mul_apply, Matrix.transpose_apply, mul_sum]
  subst hX hU hL
  conv_rhs => rw [sum4_rev]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_congr rfl fun k _ => sum_comm]
  rw [sum_comm (s := univ) (t := univ) (f := fun j k => ∑ l, _)]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  split_ifs <;> simp_all <;> ring

theorem le_paddingSize (n : ℕ) : n ≤ paddingSize n := Nat.le_pow_clog (by norm_num) n

theorem nat2_apply {R : Type*} [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    nat2 A i j = A i j := by simp [nat2]

theorem nat2_pad {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i k : ℕ) :
    nat2 (dyadicPadding A) i k =
      if n ≤ i ∧ i = k ∧ i < paddingSize n then 1 else nat2 A i k := by
  have hn := le_paddingSize n
  unfold nat2 dyadicPadding
  by_cases hi : i < paddingSize n <;> by_cases hk : k < paddingSize n <;>
    by_cases hin : i < n <;> by_cases hkn : k < n <;> simp [hi, hk, hin, hkn, Fin.ext_iff]
  all_goals first | (intros; exfalso; omega) | (simp [show n ≤ i by omega]) | (exfalso; omega)

theorem crossedSum_nat {R : Type*} [CommRing R] {m : ℕ} (A B : Matrix (Fin m) (Fin m) R) :
    crossedSum A B = ∑ i ∈ range m, ∑ j ∈ range m, ∑ k ∈ range m, ∑ l ∈ range m,
      if i < j ∧ l < k then nat2 A i k * nat2 B k j * nat2 A j l * nat2 B l i else 0 := by
  unfold crossedSum
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun l _ => ?_
  simp only [nat2_apply, Fin.lt_def]

theorem sum_range_pad {M : Type*} [AddCommMonoid M] {n N : ℕ} (hn : n ≤ N) (f : ℕ → M)
    (hf : ∀ i, n ≤ i → i < N → f i = 0) : ∑ i ∈ range N, f i = ∑ i ∈ range n, f i := by
  symm
  apply sum_subset (range_subset_range.2 hn)
  intro i hi hni; simp at hi hni; exact hf i hni hi

theorem pad_z {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (a b : ℕ)
    (h : n ≤ a ∨ n ≤ b) (hab : a ≠ b) : nat2 (dyadicPadding A) a b = 0 := by
  rw [nat2_pad, if_neg (by omega)]; unfold nat2; rw [dif_neg]; omega

theorem pad_vanish {R : Type*} [CommRing R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R)
    (i j k l : ℕ) (h : n ≤ i ∨ n ≤ j ∨ n ≤ k ∨ n ≤ l) :
    (if i < j ∧ l < k then nat2 (dyadicPadding A) i k * nat2 (dyadicPadding B) k j *
      nat2 (dyadicPadding A) j l * nat2 (dyadicPadding B) l i else 0) = 0 := by
  split_ifs with hc
  · rcases h with h | h | h | h
    · by_cases e : i = k
      · subst e; rw [pad_z B i j (Or.inl h) (by omega)]; ring
      · rw [pad_z A i k (Or.inl h) e]; ring
    · by_cases e : k = j
      · subst e; rw [pad_z A k l (Or.inl h) (by omega)]; ring
      · rw [pad_z B k j (Or.inr h) e]; ring
    · by_cases e : i = k
      · subst e; rw [pad_z B i j (Or.inl h) (by omega)]; ring
      · rw [pad_z A i k (Or.inr h) e]; ring
    · by_cases e : j = l
      · subst e; rw [pad_z B j i (Or.inl h) (by omega)]; ring
      · rw [pad_z A j l (Or.inr h) e]; ring
  · rfl

theorem two_pow_split (h a : ℕ) (ha : a < h) : 2 * 2 ^ a * 2 ^ (h - a - 1) = 2 ^ h := by
  rw [show 2 * 2 ^ a * 2 ^ (h - a - 1) = 2 ^ (a + (h - a - 1) + 1) by ring]
  congr 1; omega

theorem pairs_partition {M : Type*} [AddCommMonoid M] (h : ℕ) (g : ℕ → ℕ → M) :
    ∑ i ∈ range (2^h), ∑ j ∈ range (2^h), (if i < j then g i j else 0) =
    ∑ a ∈ range h, ∑ x ∈ range (2^a), ∑ i ∈ range (2^(h-a-1)), ∑ j ∈ range (2^(h-a-1)),
      g (2*x*2^(h-a-1) + i) ((2*x+1)*2^(h-a-1) + j) := by
  induction h generalizing g with
  | zero => simp
  | succ h ih =>
    set N := 2 ^ h with hN
    rw [show 2 ^ (h+1) = N + N by rw [pow_succ]; ring]
    conv_lhs => rw [sum_range_add]; simp only [sum_range_add]
    have e1 : ∀ i ∈ range N, ∑ j ∈ range N, (if i < N + j then g i (N + j) else 0) =
        ∑ j ∈ range N, g i (N + j) := by
      intro i hi; simp only [mem_range] at hi
      exact sum_congr rfl fun j _ => if_pos (by omega)
    have e2 : ∀ i ∈ range N, ∑ j ∈ range N, (if N + i < j then g (N + i) j else 0) = 0 := by
      intro i _; exact sum_eq_zero fun j hj => by simp only [mem_range] at hj; rw [if_neg (by omega)]
    have e3 : ∀ i ∈ range N, ∑ j ∈ range N, (if N + i < N + j then g (N + i) (N + j) else 0) =
        ∑ j ∈ range N, (if i < j then g (N + i) (N + j) else 0) := by
      intro i _; exact sum_congr rfl fun j _ => by simp only [add_lt_add_iff_left]
    simp only [sum_add_distrib, sum_congr rfl e1, sum_congr rfl e2, sum_congr rfl e3, add_zero]
    rw [ih g, ih (fun i j => g (N + i) (N + j))]
    rw [sum_range_succ']
    simp only [pow_zero, range_one, sum_singleton, mul_zero, zero_add, zero_mul, one_mul]
    rw [show h + 1 - 0 - 1 = h by omega, ← hN]
    have e4 : ∀ a ∈ range h, ∑ x ∈ range (2 ^ (a+1)), ∑ i ∈ range (2^(h+1-(a+1)-1)),
          ∑ j ∈ range (2^(h+1-(a+1)-1)),
          g (2*x*2^(h+1-(a+1)-1) + i) ((2*x+1)*2^(h+1-(a+1)-1) + j) =
        ∑ x ∈ range (2 ^ a), ∑ i ∈ range (2^(h-a-1)), ∑ j ∈ range (2^(h-a-1)),
          g (2*x*2^(h-a-1) + i) ((2*x+1)*2^(h-a-1) + j) +
        ∑ x ∈ range (2 ^ a), ∑ i ∈ range (2^(h-a-1)), ∑ j ∈ range (2^(h-a-1)),
          g (N + (2*x*2^(h-a-1) + i)) (N + ((2*x+1)*2^(h-a-1) + j)) := by
      intro a ha; simp only [mem_range] at ha
      rw [show h + 1 - (a+1) - 1 = h - a - 1 by omega, pow_succ, mul_two, sum_range_add]
      congr 1
      refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      have key := two_pow_split h a ha
      congr 1
      · calc 2 * (2^a + x) * 2^(h-a-1) + i = 2 * 2^a * 2^(h-a-1) + (2*x*2^(h-a-1) + i) := by ring
          _ = _ := by rw [key]
      · calc (2 * (2^a + x) + 1) * 2^(h-a-1) + j
              = 2 * 2^a * 2^(h-a-1) + ((2*x+1)*2^(h-a-1) + j) := by ring
          _ = _ := by rw [key]
    rw [sum_congr rfl e4, sum_add_distrib]
    simp only [sum_const_zero, zero_add]
    abel

theorem interval_sum {M : Type*} [AddCommMonoid M] {N : ℕ} (lo s : ℕ) (hs : lo + s ≤ N) (g : ℕ → M) :
    ∑ i ∈ univ.filter (fun i : Fin N => lo ≤ i.val ∧ i.val < lo + s), g i.val =
      ∑ i ∈ range s, g (lo + i) := by
  rw [sum_filter, Fin.sum_univ_eq_sum_range (fun i => if lo ≤ i ∧ i < lo + s then g i else 0),
    ← sum_filter]
  have : (range N).filter (fun i => lo ≤ i ∧ i < lo + s) = Ico lo (lo + s) := by
    ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

theorem sub_sum {M : Type*} [AddCommMonoid M] {N : ℕ} (I : Finset (Fin N)) (f : Fin N → M) :
    @Finset.sum {x : Fin N // @Membership.mem (Fin N) (Finset (Fin N)) SetLike.instMembership I x} M _
      (@univ _ (Finset.Subtype.fintype I)) (fun i => f i.val) = ∑ i ∈ I, f i :=
  Finset.sum_coe_sort I f

theorem splitTrace_eq {R : Type*} [CommRing R] {N : ℕ} (A B : Matrix (Fin N) (Fin N) R) (I J L K : Finset (Fin N)) :
    splitTrace A B I J L K = ∑ i ∈ I, ∑ l ∈ L, ∑ j ∈ J, ∑ k ∈ K, A i k * B k j * A j l * B l i := by
  simp only [splitTrace, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.submatrix_apply, sum_mul]
  rw [sub_sum I (fun x => ∑ j : L, ∑ x_1 : J, ∑ i_1 : K, A x i_1.val * B i_1.val x_1.val * A x_1.val j.val * B j.val x)]
  refine sum_congr rfl fun i _ => ?_
  rw [sub_sum L (fun j => ∑ x_1 : J, ∑ i_1 : K, A i i_1.val * B i_1.val x_1.val * A x_1.val j * B j i)]
  refine sum_congr rfl fun l _ => ?_
  rw [sub_sum J (fun j => ∑ i_1 : K, A i i_1.val * B i_1.val j * A j l * B l i)]
  refine sum_congr rfl fun j _ => ?_
  rw [sub_sum K (fun k => A i k * B k j * A j l * B l i)]

theorem splitTrace_intervals {R : Type*} [CommRing R] {N : ℕ} (A B : Matrix (Fin N) (Fin N) R)
    (i0 j0 l0 k0 s t : ℕ) (hi : i0 + s ≤ N) (hj : j0 + s ≤ N) (hl : l0 + t ≤ N) (hk : k0 + t ≤ N) :
    splitTrace A B (univ.filter (fun i : Fin N => i0 ≤ i.val ∧ i.val < i0 + s))
      (univ.filter (fun i : Fin N => j0 ≤ i.val ∧ i.val < j0 + s))
      (univ.filter (fun i : Fin N => l0 ≤ i.val ∧ i.val < l0 + t))
      (univ.filter (fun i : Fin N => k0 ≤ i.val ∧ i.val < k0 + t)) =
    ∑ i ∈ range s, ∑ j ∈ range s, ∑ l ∈ range t, ∑ k ∈ range t,
      nat2 A (i0 + i) (k0 + k) * nat2 B (k0 + k) (j0 + j) * nat2 A (j0 + j) (l0 + l) *
        nat2 B (l0 + l) (i0 + i) := by
  rw [splitTrace_eq]
  simp only [← nat2_apply]
  rw [interval_sum i0 s hi (fun i => ∑ l ∈ univ.filter (fun i : Fin N => l0 ≤ i.val ∧ i.val < l0 + t),
    ∑ j ∈ univ.filter (fun i : Fin N => j0 ≤ i.val ∧ i.val < j0 + s),
    ∑ k ∈ univ.filter (fun i : Fin N => k0 ≤ i.val ∧ i.val < k0 + t),
    nat2 A i k.val * nat2 B k.val j.val * nat2 A j.val l.val * nat2 B l.val i)]
  refine sum_congr rfl fun i _ => ?_
  rw [interval_sum l0 t hl (fun l => ∑ j ∈ univ.filter (fun i : Fin N => j0 ≤ i.val ∧ i.val < j0 + s),
    ∑ k ∈ univ.filter (fun i : Fin N => k0 ≤ i.val ∧ i.val < k0 + t),
    nat2 A (i0 + i) k.val * nat2 B k.val j.val * nat2 A j.val l * nat2 B l (i0 + i))]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [interval_sum j0 s hj (fun j => ∑ k ∈ univ.filter (fun i : Fin N => k0 ≤ i.val ∧ i.val < k0 + t),
    nat2 A (i0 + i) k.val * nat2 B k.val j * nat2 A j (l0 + l) * nat2 B (l0 + l) (i0 + i))]
  refine sum_congr rfl fun j _ => ?_
  rw [interval_sum k0 t hk (fun k =>
    nat2 A (i0 + i) k * nat2 B k (j0 + j) * nat2 A (j0 + j) (l0 + l) * nat2 B (l0 + l) (i0 + i))]

def nodePair (h a x : ℕ) : Finset (Fin (2^h)) × Finset (Fin (2^h)) :=
  (univ.filter (fun i : Fin (2^h) => 2*x*2^(h-a-1) ≤ i.val ∧ i.val < (2*x+1)*2^(h-a-1)),
   univ.filter (fun i : Fin (2^h) => (2*x+1)*2^(h-a-1) ≤ i.val ∧ i.val < (2*x+2)*2^(h-a-1)))

theorem node_bound (h a x : ℕ) (ha : a < h) (hx : x < 2^a) : (2*x+2) * 2^(h-a-1) ≤ 2^h := by
  rw [← two_pow_split h a ha]
  exact Nat.mul_le_mul_right _ (by omega)

theorem nodePair_inj (h a x a' x' : ℕ) (ha : a < h) (hx : x < 2^a) (ha' : a' < h) (hx' : x' < 2^a')
    (heq : nodePair h a x = nodePair h a' x') : a = a' ∧ x = x' := by
  have hI := congrArg Prod.fst heq
  simp only [nodePair] at hI
  set s := 2^(h-a-1) with hs
  set s' := 2^(h-a'-1) with hs'
  have spos : 0 < s := by positivity
  have spos' : 0 < s' := by positivity
  have b1 := node_bound h a x ha hx
  have b2 := node_bound h a' x' ha' hx'
  have m := fun (e : ℕ) (he : e < 2^h) => (Finset.ext_iff.mp hI ⟨e, he⟩)
  simp only [mem_filter, mem_univ, true_and] at m
  have E1 : 2*x*s = 2*(x*s) := by ring
  have E2 : (2*x+1)*s = 2*(x*s) + s := by ring
  have E3 : (2*x+2)*s = 2*(x*s) + s + s := by ring
  have E1' : 2*x'*s' = 2*(x'*s') := by ring
  have E2' : (2*x'+1)*s' = 2*(x'*s') + s' := by ring
  have E3' : (2*x'+2)*s' = 2*(x'*s') + s' + s' := by ring
  rw [E3] at b1; rw [E3'] at b2
  have m1 := m (2*x*s) (by omega)
  have m2 := m (2*x'*s') (by omega)
  have m3 := m ((2*x+1)*s - 1) (by omega)
  have m4 := m ((2*x'+1)*s' - 1) (by omega)
  rw [E1, E2, E1', E2'] at m1 m2 m3 m4
  have hss : s = s' := by omega
  have hP : x * s = x' * s' := by omega
  have hxx : x = x' := by
    rw [← hss] at hP; exact Nat.eq_of_mul_eq_mul_right spos hP
  refine ⟨?_, hxx⟩
  have := Nat.pow_right_injective (le_refl 2) hss
  omega

theorem sum_intervalSplits {M : Type*} [AddCommMonoid M] (h : ℕ)
    (F : Finset (Fin (2^h)) × Finset (Fin (2^h)) → M) :
    ∑ p ∈ intervalSplits h, F p = ∑ a ∈ range h, ∑ x ∈ range (2^a), F (nodePair h a x) := by
  have hdef : intervalSplits h = (range h).biUnion fun a => (range (2^a)).image (nodePair h a) := rfl
  rw [hdef, sum_biUnion]
  · refine sum_congr rfl fun a ha => ?_
    rw [sum_image]
    intro x hx x' hx' heq
    simp only [coe_range, Set.mem_Iio, mem_range] at ha hx hx'
    exact (nodePair_inj h a x a x' ha hx ha hx' heq).2
  · intro a ha a' ha' hne
    simp only [coe_range, Set.mem_Iio] at ha ha'
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hp'
    simp only [mem_image, mem_range] at hp hp'
    obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨x', hx', heq⟩ := hp'
    exact hne (nodePair_inj h a' x' a x ha' hx' ha hx heq).1.symm

end MD

open MD

theorem crossedSum_dyadicPadding {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    crossedSum (dyadicPadding A) (dyadicPadding B) = crossedSum A B := by
  have hn := le_paddingSize n
  rw [crossedSum_nat, crossedSum_nat]
  rw [sum_range_pad hn]
  · refine sum_congr rfl fun i hi => ?_
    rw [sum_range_pad hn]
    · refine sum_congr rfl fun j hj => ?_
      rw [sum_range_pad hn]
      · refine sum_congr rfl fun k hk => ?_
        rw [sum_range_pad hn]
        · refine sum_congr rfl fun l hl => ?_
          simp only [mem_range] at hi hj hk hl
          simp only [nat2_pad]
          simp [show ¬ n ≤ i by omega, show ¬ n ≤ j by omega, show ¬ n ≤ k by omega,
            show ¬ n ≤ l by omega]
        · intro l hl _
          exact pad_vanish A B i j k l (by omega)
      · intro k hk _
        exact sum_eq_zero fun l _ => pad_vanish A B i j k l (by omega)
    · intro j hj _
      exact sum_eq_zero fun k _ => sum_eq_zero fun l _ => pad_vanish A B i j k l (by omega)
  · intro i hi _
    exact sum_eq_zero fun j _ => sum_eq_zero fun k _ => sum_eq_zero fun l _ =>
      pad_vanish A B i j k l (by omega)

theorem crossedSum_eq_levels {R : Type*} [CommRing R] (h : ℕ)
    (A B : Matrix (Fin (2^h)) (Fin (2^h)) R) :
    crossedSum A B = ∑ a ∈ range h, ∑ x ∈ range (2^a), ∑ b ∈ range h, ∑ y ∈ range (2^b),
      trTerm (nat2 A) (nat2 B) h a x b y := by
  rw [crossedSum_nat]
  set f : ℕ → ℕ → ℕ → ℕ → R := fun i j k l => nat2 A i k * nat2 B k j * nat2 A j l * nat2 B l i
    with hf
  have e1 : ∀ i j, (∑ k ∈ range (2^h), ∑ l ∈ range (2^h),
      if i < j ∧ l < k then nat2 A i k * nat2 B k j * nat2 A j l * nat2 B l i else 0) =
      if i < j then ∑ l ∈ range (2^h), ∑ k ∈ range (2^h), (if l < k then f i j k l else 0) else 0 := by
    intro i j
    split_ifs with hij
    · rw [sum_comm]; simp [hij, hf]
    · simp [hij]
  simp only [e1]
  rw [pairs_partition]
  refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
  simp only [pairs_partition h (fun l k => f _ _ k l)]
  calc _ = ∑ i ∈ range (2^(h-a-1)), ∑ b ∈ range h, ∑ j ∈ range (2^(h-a-1)), ∑ y ∈ range (2^b), _ :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ b ∈ range h, ∑ i ∈ range (2^(h-a-1)), ∑ j ∈ range (2^(h-a-1)), ∑ y ∈ range (2^b), _ :=
        sum_comm
    _ = ∑ b ∈ range h, ∑ i ∈ range (2^(h-a-1)), ∑ y ∈ range (2^b), ∑ j ∈ range (2^(h-a-1)), _ :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ b ∈ range h, ∑ y ∈ range (2^b), ∑ i ∈ range (2^(h-a-1)), ∑ j ∈ range (2^(h-a-1)), _ :=
        sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      refine sum_congr rfl fun b _ => sum_congr rfl fun y _ => ?_
      simp only [trTerm, hf]

theorem trTerm_eq_rowForm {R : Type*} [CommRing R] (A B : ℕ → ℕ → R) (h a x b y : ℕ) :
    trTerm A B h a x b y =
      let s := 2 ^ (h - a - 1)
      let t := 2 ^ (h - b - 1)
      ∑ i ∈ range s, ∑ j ∈ range s,
        (∑ k ∈ range t, A (2*x*s + i) ((2*y+1)*t + k) * B ((2*y+1)*t + k) ((2*x+1)*s + j)) *
        (∑ l ∈ range t, A ((2*x+1)*s + j) (2*y*t + l) * B (2*y*t + l) (2*x*s + i)) := by
  simp only [trTerm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_mul_sum, sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem trTerm_eq_colForm {R : Type*} [CommRing R] (A B : ℕ → ℕ → R) (h a x b y : ℕ) :
    trTerm A B h a x b y =
      let s := 2 ^ (h - a - 1)
      let t := 2 ^ (h - b - 1)
      ∑ k ∈ range t, ∑ l ∈ range t,
        (∑ j ∈ range s, B ((2*y+1)*t + k) ((2*x+1)*s + j) * A ((2*x+1)*s + j) (2*y*t + l)) *
        (∑ i ∈ range s, B (2*y*t + l) (2*x*s + i) * A (2*x*s + i) ((2*y+1)*t + k)) := by
  simp only [trTerm, sum_mul_sum]
  rw [sum4_rev]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem uncrossedSum_eq_products {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    uncrossedSum A B =
      let X : Matrix (Fin n) (Fin n) R := fun i k => A i k * B k i
      let U : Matrix (Fin n) (Fin n) R := fun i j => if i < j then 1 else 0
      let L : Matrix (Fin n) (Fin n) R := fun l k => if l < k then 1 else 0
      ∑ j, ∑ l, X j l * (L * (X.transpose * U)) l j :=
  uncrossed_aux A B _ _ _ rfl rfl rfl

theorem dyadicPadding_inv {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hA : IsUnit A.det) :
    (dyadicPadding A)⁻¹ = dyadicPadding A⁻¹ := by
  have hn := le_paddingSize n
  apply Matrix.inv_eq_right_inv
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  have e1 : ∀ k : Fin (paddingSize n), dyadicPadding A ⟨i, hi⟩ k * dyadicPadding A⁻¹ k ⟨j, hj⟩ =
      (fun k : ℕ => nat2 (dyadicPadding A) i k * nat2 (dyadicPadding A⁻¹) k j) k.val := by
    intro k; simp only [← nat2_apply]
  rw [sum_congr rfl fun k _ => e1 k, Fin.sum_univ_eq_sum_range
    (fun k : ℕ => nat2 (dyadicPadding A) i k * nat2 (dyadicPadding A⁻¹) k j)]
  by_cases hin : i < n
  · rw [sum_range_pad hn]
    swap
    · intro k hk _; rw [pad_z A i k (Or.inr hk) (by omega)]; ring
    by_cases hjn : j < n
    · have := congrFun (congrFun hAB ⟨i, hin⟩) ⟨j, hjn⟩
      have h2 : ∑ k ∈ range n, nat2 A i k * nat2 A⁻¹ k j =
          ∑ k : Fin n, A ⟨i, hin⟩ k * A⁻¹ k ⟨j, hjn⟩ := by
        rw [← Fin.sum_univ_eq_sum_range]; refine sum_congr rfl fun k _ => ?_; simp [nat2, hin, hjn]
      rw [Matrix.mul_apply, Matrix.one_apply, ← h2] at this
      simp only [Fin.mk.injEq] at this ⊢
      rw [← this]
      refine sum_congr rfl fun k hk => ?_
      simp only [mem_range] at hk
      rw [nat2_pad, nat2_pad, if_neg (by omega), if_neg (by omega)]
    · rw [sum_eq_zero]
      · rw [if_neg]; simp only [Fin.mk.injEq]; omega
      · intro k hk; simp only [mem_range] at hk
        rw [pad_z A⁻¹ k j (Or.inr (by omega)) (by omega)]; ring
  · rw [sum_eq_single i]
    · rw [nat2_pad, if_pos ⟨by omega, rfl, hi⟩, one_mul, nat2_pad]
      have : nat2 A⁻¹ i j = 0 := by unfold nat2; rw [dif_neg]; omega
      rw [this]
      by_cases e : i = j
      · subst e; simp [hi]; omega
      · simp [e]
    · intro k _ hk; rw [pad_z A i k (Or.inl (by omega)) (Ne.symm hk)]; ring
    · intro h; simp at h; omega

namespace MD

theorem splitTrace_nodePair {R : Type*} [CommRing R] (h : ℕ) (A B : Matrix (Fin (2^h)) (Fin (2^h)) R)
    (a x b y : ℕ) (ha : a < h) (hx : x < 2^a) (hb : b < h) (hy : y < 2^b) :
    splitTrace A B (nodePair h a x).1 (nodePair h a x).2 (nodePair h b y).1 (nodePair h b y).2 =
      trTerm (nat2 A) (nat2 B) h a x b y := by
  have b1 := node_bound h a x ha hx
  have b2 := node_bound h b y hb hy
  simp only [nodePair]
  set s := 2^(h-a-1) with hs
  set t := 2^(h-b-1) with ht
  have hI : univ.filter (fun i : Fin (2^h) => 2*x*s ≤ i.val ∧ i.val < (2*x+1)*s) =
      univ.filter (fun i : Fin (2^h) => 2*x*s ≤ i.val ∧ i.val < 2*x*s + s) := by
    rw [show (2*x+1)*s = 2*x*s + s by ring]
  have hL : univ.filter (fun i : Fin (2^h) => 2*y*t ≤ i.val ∧ i.val < (2*y+1)*t) =
      univ.filter (fun i : Fin (2^h) => 2*y*t ≤ i.val ∧ i.val < 2*y*t + t) := by
    rw [show (2*y+1)*t = 2*y*t + t by ring]
  rw [hI, hL, show (2*x+2)*s = (2*x+1)*s + s by ring, show (2*y+2)*t = (2*y+1)*t + t by ring]
  rw [splitTrace_intervals A B (2*x*s) ((2*x+1)*s) (2*y*t) ((2*y+1)*t) s t
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)]
  rfl

end MD

theorem crossed_sum_trace_decomposition {R : Type*} [CommRing R] [CharP R 2]
    (h : ℕ) (A : Matrix (Fin (2^h)) (Fin (2^h)) R) (hA : IsUnit A.det) :
    crossedSum A A⁻¹ =
      ∑ IJ ∈ intervalSplits h, ∑ LK ∈ intervalSplits h,
        splitTrace A A⁻¹ IJ.1 IJ.2 LK.1 LK.2 := by
  rw [crossedSum_eq_levels, sum_intervalSplits]
  refine sum_congr rfl fun a ha => sum_congr rfl fun x hx => ?_
  rw [sum_intervalSplits]
  refine sum_congr rfl fun b hb => sum_congr rfl fun y hy => ?_
  simp only [mem_range] at ha hx hb hy
  rw [splitTrace_nodePair h A A⁻¹ a x b y ha hx hb hy]

end OPS

open OddPermSum.Evaluation

theorem solution {R : Type*} [CommRing R] [CharP R 2]
    (h : ℕ) (A : Matrix (Fin (2^h)) (Fin (2^h)) R) (hA : IsUnit A.det) :
    crossedSum A A⁻¹ =
      ∑ IJ ∈ intervalSplits h, ∑ LK ∈ intervalSplits h,
        splitTrace A A⁻¹ IJ.1 IJ.2 LK.1 LK.2 := OPS.crossed_sum_trace_decomposition h A hA
