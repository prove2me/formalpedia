-- Prove2me | solution 1 for ErdosHajnal.eh_to_viral
-- status  : ACCEPTED   (disprove)
-- author  : @queelius
-- created : 2026-12-06T07:16:56.121974+00:00
-- url     : https://prove2.me/submissions/f3de0997-0272-4c10-a17b-5c526cb7f1e2

import Mathlib
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_93.hex_6d.Def_ErdosHajnal_Viral

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnalDisproof

open Classical

private def wh {m : ℕ} (x y : Fin m → Bool) : ℝ :=
  ∏ i : Fin m, if (x i && y i) then (-1 : ℝ) else 1

private theorem wh_symm {m : ℕ} (x y : Fin m → Bool) : wh x y = wh y x := by
  unfold wh
  congr 1; funext i
  rw [Bool.and_comm]

private theorem wh_eq_one_or_neg_one {m : ℕ} (x y : Fin m → Bool) :
    wh x y = 1 ∨ wh x y = -1 := by
  unfold wh
  induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
  | empty => left; simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    by_cases hxy : (x a && y a) = true
    · rw [if_pos hxy]
      rcases ih with h | h
      · right; rw [h]; norm_num
      · left; rw [h]; norm_num
    · rw [if_neg hxy]
      rcases ih with h | h
      · left; rw [h]; norm_num
      · right; rw [h]; norm_num

private theorem wh_mul_factor (a b c : Bool) :
    (if (a && c) then (-1 : ℝ) else 1) * (if (b && c) then (-1 : ℝ) else 1) =
    (if (xor a b && c) then (-1 : ℝ) else 1) := by
  cases a <;> cases b <;> cases c <;> norm_num

private theorem wh_orthog {m : ℕ} (x y : Fin m → Bool) :
    ∑ z : Fin m → Bool, wh x z * wh y z = if x = y then (2 : ℝ) ^ m else 0 := by
  have hprod : ∀ z : Fin m → Bool,
      wh x z * wh y z = ∏ i : Fin m, (if (xor (x i) (y i) && z i) then (-1 : ℝ) else 1) := by
    intro z
    unfold wh
    rw [← Finset.prod_mul_distrib]
    congr 1; funext i
    exact wh_mul_factor (x i) (y i) (z i)
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun i b => if (xor (x i) (y i) && b) then (-1 : ℝ) else 1)]
  have hterm : ∀ i : Fin m,
      (∑ b : Bool, if (xor (x i) (y i) && b) then (-1 : ℝ) else 1) =
        if x i = y i then (2 : ℝ) else 0 := by
    intro i
    cases x i <;> cases y i <;> simp
  simp_rw [hterm]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp only [hxy, ↓reduceIte]
    have ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem sq_sum_le_card_mul {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∑ x ∈ S, f x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, (f x) ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand : ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 =
      2 * ((S.card : ℝ) * ∑ x ∈ S, (f x) ^ 2 - (∑ x ∈ S, f x) ^ 2) := by
    have hstep : ∀ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 =
        (S.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ S, f y) + ∑ y ∈ S, (f y) ^ 2 := by
      intro x _
      have h1 : ∀ y ∈ S, (f x - f y) ^ 2 = (f x) ^ 2 - 2 * f x * f y + (f y) ^ 2 := by
        intro y _; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    have hmul : ∑ x ∈ S, 2 * f x = 2 * ∑ x ∈ S, f x := by rw [← Finset.mul_sum]
    rw [hmul]; ring
  linarith

private theorem wh_bilinear_bound {k : ℕ} (S : Finset (Fin (2 * k) → Bool)) :
    |∑ x ∈ S, ∑ y ∈ S, wh x y| ≤ (2 : ℝ) ^ k * (S.card : ℝ) := by
  let A : (Fin (2 * k) → Bool) → ℝ := fun z => ∑ x ∈ S, wh x z
  have hsum_sq : ∑ z : Fin (2 * k) → Bool, (A z) ^ 2 = (S.card : ℝ) * (2 : ℝ) ^ (2 * k) := by
    have h1 : ∀ z, (A z) ^ 2 = ∑ x ∈ S, ∑ y ∈ S, wh x z * wh y z := by
      intro z
      dsimp [A]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
    simp_rw [h1]
    rw [Finset.sum_comm]
    calc ∑ x ∈ S, ∑ z : Fin (2 * k) → Bool, ∑ y ∈ S, wh x z * wh y z
        = ∑ x ∈ S, ∑ y ∈ S, ∑ z : Fin (2 * k) → Bool, wh x z * wh y z := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x ∈ S, ∑ y ∈ S, (if x = y then (2 : ℝ) ^ (2 * k) else 0) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => wh_orthog x y
      _ = ∑ x ∈ S, (2 : ℝ) ^ (2 * k) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            simp [hx]
      _ = (S.card : ℝ) * (2 : ℝ) ^ (2 * k) := by simp
  have hcs : (∑ x ∈ S, A x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, (A x) ^ 2 :=
    sq_sum_le_card_mul S A
  have hle_univ : ∑ x ∈ S, (A x) ^ 2 ≤ ∑ z : Fin (2 * k) → Bool, (A z) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun z => sq_nonneg (A z))
  have hS_nonneg : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hsq_le : (∑ x ∈ S, ∑ y ∈ S, wh x y) ^ 2 ≤ ((2 : ℝ) ^ k * (S.card : ℝ)) ^ 2 := by
    have hsum_eq : (∑ x ∈ S, ∑ y ∈ S, wh x y) = ∑ x ∈ S, A x := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => wh_symm x y
    rw [hsum_eq]
    calc (∑ x ∈ S, A x) ^ 2
        ≤ (S.card : ℝ) * ∑ x ∈ S, (A x) ^ 2 := hcs
      _ ≤ (S.card : ℝ) * ∑ z : Fin (2 * k) → Bool, (A z) ^ 2 :=
            mul_le_mul_of_nonneg_left hle_univ hS_nonneg
      _ = (S.card : ℝ) * ((S.card : ℝ) * (2 : ℝ) ^ (2 * k)) := by rw [hsum_sq]
      _ = ((2 : ℝ) ^ k * (S.card : ℝ)) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm k 2]
            ring
  have hrhs_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ k * (S.card : ℝ) := by positivity
  exact abs_le_of_sq_le_sq hsq_le hrhs_nonneg

private def whGraph (m : ℕ) : SimpleGraph (Fin m → Bool) where
  Adj x y := x ≠ y ∧ wh x y = -1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [wh_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem card_induce_neighborSet {V : Type} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) (x : V) (hx : x ∈ S) :
    Nat.card ((G.induce (S : Set V)).neighborSet ⟨x, hx⟩) =
      (S.filter (fun y => G.Adj x y)).card := by
  have e : ((G.induce (S : Set V)).neighborSet ⟨x, hx⟩) ≃
      {y : V // y ∈ S.filter (fun y => G.Adj x y)} :=
    { toFun := fun ⟨⟨y, hy⟩, hadj⟩ => ⟨y, Finset.mem_filter.mpr ⟨hy, hadj⟩⟩
      invFun := fun ⟨y, hy⟩ => ⟨⟨y, (Finset.mem_filter.mp hy).1⟩, (Finset.mem_filter.mp hy).2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem card_induce_compl_neighborSet {V : Type} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) (x : V) (hx : x ∈ S) :
    Nat.card (((G.induce (S : Set V))ᶜ).neighborSet ⟨x, hx⟩) =
      (S.filter (fun y => x ≠ y ∧ ¬ G.Adj x y)).card := by
  have e : (((G.induce (S : Set V))ᶜ).neighborSet ⟨x, hx⟩) ≃
      {y : V // y ∈ S.filter (fun y => x ≠ y ∧ ¬ G.Adj x y)} :=
    { toFun := fun ⟨⟨y, hy⟩, hadj⟩ =>
        ⟨y, Finset.mem_filter.mpr ⟨hy, fun h => hadj.1 (Subtype.ext h), hadj.2⟩⟩
      invFun := fun ⟨y, hy⟩ =>
        ⟨⟨y, (Finset.mem_filter.mp hy).1⟩,
         ⟨fun h => (Finset.mem_filter.mp hy).2.1 (congrArg Subtype.val h),
          (Finset.mem_filter.mp hy).2.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem row_sum_wh {m : ℕ} (S : Finset (Fin m → Bool)) (x : Fin m → Bool) (hx : x ∈ S) :
    ∑ y ∈ S, wh x y =
      wh x x + ((S.filter (fun y => x ≠ y ∧ ¬ (whGraph m).Adj x y)).card : ℝ) -
        ((S.filter (fun y => (whGraph m).Adj x y)).card : ℝ) := by
  have hsplit := Finset.add_sum_erase S (fun y => wh x y) hx
  rw [← hsplit]
  have hpart : ∀ y ∈ S.erase x,
      wh x y = (if (whGraph m).Adj x y then (-1 : ℝ) else 1) := by
    intro y hy
    have hne : x ≠ y := (Finset.mem_erase.mp hy).1.symm
    rcases wh_eq_one_or_neg_one x y with h1 | hneg
    · have hnot : ¬ (whGraph m).Adj x y := by
        intro hadj; linarith [hadj.2]
      simp [h1, hnot]
    · have hadj : (whGraph m).Adj x y := ⟨hne, hneg⟩
      simp [hneg, hadj]
  rw [Finset.sum_congr rfl hpart]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hf1 : (S.erase x).filter (fun y => (whGraph m).Adj x y) =
      S.filter (fun y => (whGraph m).Adj x y) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hy⟩, ha⟩ => ⟨hy, ha⟩, fun ⟨hy, ha⟩ => ⟨⟨ha.ne.symm, hy⟩, ha⟩⟩
  have hf2 : (S.erase x).filter (fun y => ¬ (whGraph m).Adj x y) =
      S.filter (fun y => x ≠ y ∧ ¬ (whGraph m).Adj x y) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨hne, hy⟩, hna⟩ => ⟨hy, hne.symm, hna⟩,
           fun ⟨hy, hne, hna⟩ => ⟨⟨hne.symm, hy⟩, hna⟩⟩
  rw [hf1, hf2]
  ring

private theorem deg_add_nondeg {m : ℕ} (S : Finset (Fin m → Bool)) (x : Fin m → Bool) (hx : x ∈ S) :
    ((S.filter (fun y => (whGraph m).Adj x y)).card : ℝ) +
      ((S.filter (fun y => x ≠ y ∧ ¬ (whGraph m).Adj x y)).card : ℝ) = (S.card : ℝ) - 1 := by
  have h1 : (S.erase x).filter (fun y => (whGraph m).Adj x y) =
      S.filter (fun y => (whGraph m).Adj x y) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hy⟩, ha⟩ => ⟨hy, ha⟩, fun ⟨hy, ha⟩ => ⟨⟨ha.ne.symm, hy⟩, ha⟩⟩
  have h2 : (S.erase x).filter (fun y => ¬ (whGraph m).Adj x y) =
      S.filter (fun y => x ≠ y ∧ ¬ (whGraph m).Adj x y) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨hne, hy⟩, hna⟩ => ⟨hy, hne.symm, hna⟩,
           fun ⟨hy, hne, hna⟩ => ⟨⟨hne.symm, hy⟩, hna⟩⟩
  have hsum : ∑ _y ∈ S.erase x, (1 : ℝ) =
      ∑ y ∈ S.erase x, (if (whGraph m).Adj x y then (1 : ℝ) else 1) := by
    refine Finset.sum_congr rfl fun y _ => by split_ifs <;> rfl
  rw [Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      mul_one, mul_one, h1, h2] at hsum
  have herase : ((S.erase x).card : ℝ) + 1 = (S.card : ℝ) := by
    have hnat : (S.erase x).card + 1 = S.card := by
      rw [Finset.card_erase_of_mem hx]
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨x, hx⟩
      omega
    exact_mod_cast hnat
  linarith

private theorem whGraph_epsRestricted_card_le {k : ℕ} (S : Finset (Fin (2 * k) → Bool))
    (hres : ErdosHajnal.EpsRestricted (whGraph (2 * k)) S (1 / 4)) :
    (S.card : ℝ) ≤ 2 * (2 : ℝ) ^ k + 4 := by
  by_cases hS : S.card = 0
  · rw [hS]; simp; positivity
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
  have hbil := wh_bilinear_bound S
  rcases hres with hdeg | hnondeg
  · have hrow_ge : ∀ x ∈ S, (1 / 2 : ℝ) * (S.card : ℝ) - 2 ≤ ∑ y ∈ S, wh x y := by
      intro x hx
      have hd := hdeg ⟨x, hx⟩
      rw [card_induce_neighborSet (whGraph (2 * k)) S x hx] at hd
      have hrow := row_sum_wh S x hx
      have htot := deg_add_nondeg S x hx
      have hxx : (-1 : ℝ) ≤ wh x x := by
        rcases wh_eq_one_or_neg_one x x with h1 | h2 <;> linarith
      linarith
    have hsum_ge : (S.card : ℝ) * ((1 / 2 : ℝ) * (S.card : ℝ) - 2) ≤ ∑ x ∈ S, ∑ y ∈ S, wh x y := by
      calc (S.card : ℝ) * ((1 / 2 : ℝ) * (S.card : ℝ) - 2)
          = ∑ _x ∈ S, ((1 / 2 : ℝ) * (S.card : ℝ) - 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ S, ∑ y ∈ S, wh x y := Finset.sum_le_sum hrow_ge
    have hupper : ∑ x ∈ S, ∑ y ∈ S, wh x y ≤ (2 : ℝ) ^ k * (S.card : ℝ) := (abs_le.mp hbil).2
    nlinarith
  · have hrow_le : ∀ x ∈ S, ∑ y ∈ S, wh x y ≤ 2 - (1 / 2 : ℝ) * (S.card : ℝ) := by
      intro x hx
      have hd := hnondeg ⟨x, hx⟩
      rw [card_induce_compl_neighborSet (whGraph (2 * k)) S x hx] at hd
      have hd' : ((S.filter (fun y => x ≠ y ∧ ¬ (whGraph (2 * k)).Adj x y)).card : ℝ) ≤
          (1 / 4 : ℝ) * (S.card : ℝ) := by convert hd using 1; congr 2; ext y; simp
      have hrow := row_sum_wh S x hx
      have htot := deg_add_nondeg S x hx
      have hxx : wh x x ≤ (1 : ℝ) := by
        rcases wh_eq_one_or_neg_one x x with h1 | h2 <;> linarith
      linarith
    have hsum_le : ∑ x ∈ S, ∑ y ∈ S, wh x y ≤ (S.card : ℝ) * (2 - (1 / 2 : ℝ) * (S.card : ℝ)) := by
      calc ∑ x ∈ S, ∑ y ∈ S, wh x y
          ≤ ∑ _x ∈ S, (2 - (1 / 2 : ℝ) * (S.card : ℝ)) := Finset.sum_le_sum hrow_le
        _ = (S.card : ℝ) * (2 - (1 / 2 : ℝ) * (S.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hlower : -((2 : ℝ) ^ k * (S.card : ℝ)) ≤ ∑ x ∈ S, ∑ y ∈ S, wh x y := (abs_le.mp hbil).1
    nlinarith

private theorem eh_empty : ErdosHajnalConjectureFor (⊥ : SimpleGraph Empty) := by
  refine ⟨1, by norm_num, fun {V} _ G hnot => False.elim (hnot ?_)⟩
  exact ⟨⟨⟨Empty.elim, fun {a} => a.elim⟩, fun {a} => a.elim⟩⟩

private theorem indCopies_empty {V : Type} [Fintype V] (G : SimpleGraph V) :
    ErdosHajnal.indCopies (⊥ : SimpleGraph Empty) G = 1 := by
  unfold ErdosHajnal.indCopies
  have e : {S : Finset V // Nonempty (G.induce (S : Set V) ≃g (⊥ : SimpleGraph Empty))} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨∅, ⟨{
        toFun := fun ⟨_, hx⟩ => False.elim (by simp at hx)
        invFun := Empty.elim
        left_inv := fun ⟨_, hx⟩ => False.elim (by simp at hx)
        right_inv := fun a => a.elim
        map_rel_iff' := fun {a _} => False.elim (by simpa using a.2)
      }⟩⟩
      left_inv := fun ⟨S, ⟨iso⟩⟩ => by
        apply Subtype.ext
        ext x
        simp only [Finset.notMem_empty]
        exact ⟨False.elim, fun hx => (iso ⟨x, hx⟩).elim⟩
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_unit]

private theorem not_viral_empty : ¬ ErdosHajnal.Viral (⊥ : SimpleGraph Empty) := by
  rintro ⟨d, _hd_pos, hviral⟩
  let k : ℕ := 2 * d + 5
  have hcopies : (ErdosHajnal.indCopies (⊥ : SimpleGraph Empty) (whGraph (2 * k)) : ℝ) ≤
      ((1 / 4 : ℝ) ^ d * (Fintype.card (Fin (2 * k) → Bool) : ℝ)) ^ (Nat.card Empty) := by
    rw [indCopies_empty, Nat.card_eq_fintype_card, Fintype.card_empty, pow_zero]
    norm_num
  obtain ⟨S, hres, hcard_ge⟩ :=
    hviral (1 / 4) (by norm_num) (by norm_num) (whGraph (2 * k)) hcopies
  have hcard_le := whGraph_epsRestricted_card_le S hres
  have hV : (Fintype.card (Fin (2 * k) → Bool) : ℝ) = (2 : ℝ) ^ (2 * k) := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rw [hV] at hcard_ge
  have hpow2k : (2 : ℝ) ^ k = 32 * (4 : ℝ) ^ d := by
    have hk : k = 2 * d + 5 := rfl
    rw [hk, pow_add, pow_mul]
    norm_num
    ring
  have hpow22k : (1 / 4 : ℝ) ^ d * (2 : ℝ) ^ (2 * k) = 1024 * (4 : ℝ) ^ d := by
    rw [mul_comm 2 k, pow_mul, hpow2k]
    have hmul : (1 / 4 : ℝ) ^ d * (4 : ℝ) ^ d = 1 := by
      rw [← mul_pow]; norm_num
    calc (1 / 4 : ℝ) ^ d * (32 * (4 : ℝ) ^ d) ^ 2
        = 1024 * (((1 / 4 : ℝ) ^ d * (4 : ℝ) ^ d) * (4 : ℝ) ^ d) := by ring
      _ = 1024 * (4 : ℝ) ^ d := by rw [hmul, one_mul]
  rw [hpow22k] at hcard_ge
  rw [hpow2k] at hcard_le
  have h4d_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ d := by
    have : (1 : ℝ) ^ d ≤ (4 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
    simpa using this
  linarith

end ErdosHajnalDisproof

theorem solution :
    ¬ (∀ {W : Type} [Finite W] (H : SimpleGraph W),
      ErdosHajnalConjectureFor H → ErdosHajnal.Viral H) := by
  intro h
  exact ErdosHajnalDisproof.not_viral_empty (h (⊥ : SimpleGraph Empty) ErdosHajnalDisproof.eh_empty)
