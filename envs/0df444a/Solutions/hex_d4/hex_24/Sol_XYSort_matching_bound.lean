-- Prove2me | solution 1 for XYSort.matching_bound
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-15T19:40:59.542776+00:00
-- url     : https://prove2.me/submissions/56110461-684a-4ef5-9084-a67bac575601

import Definitions.hex_20.hex_9f.Def_XYMatching
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Int.Basic
import Theorems.hex_b0.hex_69.Thm_XYSort_scale_bound
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace XYSort
open Finset

private theorem card_exchange {X Y : Type} [Fintype X] [Fintype Y]
    (read : X → Y) (write : X → Y → X)
    (hr : ∀ x y, read (write x y) = y)
    (hw : ∀ x y, write (write x y) (read x) = x)
    (s t : Finset X) (u : X → Finset Y)
    (he : ∀ x y, write x y ∈ s ↔ x ∈ t ∧ y ∈ u x) :
    s.card * Fintype.card Y = ∑ x ∈ t, (u x).card := by
  classical
  have eq : (s ×ˢ (univ : Finset Y)).card = (t.sigma u).card := by
    refine card_bij' (fun v _ => ⟨write v.1 v.2, read v.1⟩)
      (fun v _ => (write v.1 v.2, read v.1)) ?_ ?_ ?_ ?_
    · rintro ⟨x,y⟩ h
      simp only [mem_sigma, ← he, hw]
      exact (mem_product.mp h).1
    · rintro ⟨x,y⟩ h
      exact mem_product.mpr ⟨(he x y).mpr (mem_sigma.mp h), mem_univ _⟩
    · rintro ⟨x,y⟩ h
      simp [hw, hr]
    · rintro ⟨x,y⟩ h
      simp [hw, hr]
  simpa only [card_product, card_univ, card_sigma] using eq

private theorem card_exchange_le {X : Type} [Fintype X] {n : ℕ} (hn : 0 < n) (k : ℕ)
    (read : X → Fin n) (write : X → Fin n → X)
    (hr : ∀ x y, read (write x y) = y)
    (hw : ∀ x y, write (write x y) (read x) = x)
    (s t : Finset X) (u : X → Finset (Fin n))
    (hu : ∀ x, k * (u x).card ≤ n)
    (he : ∀ x y, write x y ∈ s ↔ x ∈ t ∧ y ∈ u x) :
    k * s.card ≤ t.card := by
  have eq := card_exchange read write hr hw s t u he
  rw [Fintype.card_fin] at eq
  apply Nat.le_of_mul_le_mul_right _ hn
  rw [Nat.mul_assoc, eq]
  classical
  clear eq he
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.add_comm _ n]
    exact Nat.add_le_add (hu a) ih

variable {n r : ℕ}
theorem active_count (f : Cell n → Cell n) (p : Cell r) :
    n^2 * (univ.filter (fun x : Tup n r => entry x p ∈ active f)).card =
    Fintype.card (Tup n r) * (active f).card := by
  let s := univ.filter (fun x : Tup n r => entry x p ∈ active f)
  have eq := card_exchange (fun x : Tup n r => entry x p)
    (fun x y => (Function.update x.1 p.1 y.1, Function.update x.2 p.2 y.2))
    (by intros; simp [entry]) (by intros; simp [entry])
    s univ (fun _ => active f) (by intros; simp only [s, Finset.mem_filter]; simp [entry])
  rw [Nat.mul_comm]
  simpa [Cell, s, sq] using eq

theorem collision_count (hn : 0 < n) (f : Cell n → Cell n) (c : Cell n → ℕ)
    (hs : sparse f c r) (p q : Cell r) (hne : p ≠ q) :
    4 * r^2 * (univ.filter (fun x : Tup n r => entry x p ∈ active f ∧
      entry x q ∈ active f ∧ c (entry x q) = c (entry x p))).card ≤
    (univ.filter (fun x : Tup n r => entry x p ∈ active f)).card := by
  by_cases h : p.1 = q.1
  · have hd : p.2 ≠ q.2 := fun he => hne (Prod.ext h he)
    refine card_exchange_le hn _ (fun x : Tup n r => x.2 q.2)
      (fun x y => (x.1, Function.update x.2 q.2 y))
      (by intros; simp) (by intros; simp) _ _
      (fun x => univ.filter (fun j => (x.1 q.1,j) ∈ active f ∧
        c (x.1 q.1,j) = c (entry x p))) (fun x => (hs _ _).1) ?_
    intros
    simp only [Finset.mem_filter]; simp [entry, hd]
  · refine card_exchange_le hn _ (fun x : Tup n r => x.1 q.1)
      (fun x y => (Function.update x.1 q.1 y, x.2))
      (by intros; simp) (by intros; simp) _ _
      (fun x => univ.filter (fun j => (j,x.2 q.2) ∈ active f ∧
        c (j,x.2 q.2) = c (entry x p))) (fun x => (hs _ _).2) ?_
    intros
    simp only [Finset.mem_filter]; simp [entry, h]
end XYSort

open Finset
namespace XYSort

private theorem graph_count {V P : Type} [Fintype V] (a : V → ℤ) (D : Finset (V × P))
    (dst : V → P → V)
    (hs : ∀ x p, (x,p) ∈ D → (dst x p,p) ∈ D ∧ dst (dst x p) p = x)
    (hn : ∀ x p, (x,p) ∈ D → a x ≠ a (dst x p))
    (hu : ∀ x p q, (x,p) ∈ D → (x,q) ∈ D →
      Nat.log 2 (a x - a (dst x p)).natAbs = Nat.log 2 (a x - a (dst x q)).natAbs → p = q) :
    D.card ≤ 4 * Fintype.card V * Nat.clog 2 (Fintype.card V) := by
  classical
  let f : V × P → V × V := fun t => (t.1, dst t.1 t.2)
  have hi : Set.InjOn f D := by
    rintro ⟨x,p⟩ hp ⟨y,q⟩ hq h
    change (x, dst x p) = (y, dst y q) at h
    obtain ⟨rfl, he⟩ := Prod.mk.inj h
    rw [hu x p q hp hq (by rw [he])]
  rw [← card_image_of_injOn hi]
  apply XYSort.scale_bound a
  · intro x y h
    obtain ⟨⟨u,p⟩, hp, he⟩ := mem_image.mp h
    change (u, dst u p) = (x, y) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact mem_image.mpr ⟨(dst u p,p), (hs u p hp).1, Prod.ext rfl (hs u p hp).2⟩
  · intro x y h
    obtain ⟨⟨u,p⟩, hp, he⟩ := mem_image.mp h
    change (u, dst u p) = (x, y) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hn u p hp
  · intro x y z h k hl
    obtain ⟨⟨u,p⟩, hp, he⟩ := mem_image.mp h
    obtain ⟨⟨v,q⟩, hq, hf⟩ := mem_image.mp k
    change (u, dst u p) = (x, y) at he
    change (v, dst v q) = (x, z) at hf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨hv, hz⟩ := Prod.mk.inj hf
    subst v z
    rw [hu u p q hp hq hl]

private theorem sum_change {n r : ℕ} (A : Fin n → ℤ) (x : Fin r → Fin n) (i : Fin r) (b : Fin n) :
    (∑ j, A (x j)) - (∑ j, A (Function.update x i b j)) = A (x i) - A b := by
  have h : (∑ j ∈ univ.erase i, A (Function.update x i b j)) =
      ∑ j ∈ univ.erase i, A (x j) := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [← add_sum_erase _ (fun j => A (x j)) (mem_univ i),
    ← add_sum_erase _ (fun j => A (Function.update x i b j)) (mem_univ i), h,
    Function.update_self]
  omega

variable {n r : ℕ}

theorem flip_inv (f : Cell n → Cell n) (hf : Function.Involutive f) (x : Tup n r) (p : Cell r) :
    flipAt f (flipAt f x p) p = x := by
  simp [flipAt, entry, hf _]

theorem flip_active (f : Cell n → Cell n) (hf : Function.Involutive f) (x : Tup n r) (p : Cell r)
    (h : entry x p ∈ active f) : entry (flipAt f x p) p ∈ active f := by
  have he : entry (flipAt f x p) p = f (entry x p) := by simp [entry, flipAt]
  rw [he]
  simp only [active, mem_filter, mem_univ, true_and, hf _] at h ⊢
  exact Ne.symm h

theorem good_bound (A B : Fin n → ℤ) (f : Cell n → Cell n) (hf : Function.Involutive f)
    (hv : ∀ e ∈ active f, val A B e ≠ val A B (f e)) (r : ℕ) :
    (good f (color A B f) r).card ≤
      4 * Fintype.card (Tup n r) * Nat.clog 2 (Fintype.card (Tup n r)) := by
  classical
  let a : Tup n r → ℤ := fun x => (∑ j, A (x.1 j)) + (∑ j, B (x.2 j))
  have diff (x : Tup n r) (p : Cell r) :
      a x - a (flipAt f x p) = val A B (entry x p) - val A B (f (entry x p)) := by
    have ha := sum_change A x.1 p.1 (f (entry x p)).1
    have hb := sum_change B x.2 p.2 (f (entry x p)).2
    simp only [a, flipAt, val, entry] at *
    omega
  apply graph_count a _ (flipAt f)
  · intro x p h
    simp only [good, mem_filter, mem_univ, true_and, flip_inv f hf] at h ⊢
    exact ⟨⟨flip_active f hf x p h.1, h.2.2, h.2.1⟩, True.intro⟩
  · intro x p h he
    simp only [good, mem_filter, mem_univ, true_and] at h
    have hd := diff x p
    rw [he, sub_self] at hd
    exact hv _ h.1 (sub_eq_zero.mp hd.symm)
  · intro x p q hp hq he
    simp only [good, mem_filter, mem_univ, true_and] at hp hq
    rw [diff, diff] at he
    exact hq.2.1 p hp.1 he

end XYSort

namespace XYSort
open Finset

private theorem times_sum {ι : Type} (s : Finset ι) (k : ℕ) (g : ι → ℕ) :
    k * ∑ i ∈ s, g i = ∑ i ∈ s, k * g i := by
  simpa only [nsmul_eq_mul, Nat.cast_id] using (sum_nsmul s k g).symm

private theorem half_remains {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (f : Cell n → Cell n) (hf : Function.Involutive f) (c : Cell n → ℕ)
    (hs : sparse f c r) (p : Cell r) :
    Fintype.card (Tup n r) * (active f).card ≤
      (2 * n^2) * ((good f c r).filter (fun e => e.2 = p)).card := by
  classical
  let D := univ.filter (fun x : Tup n r => entry x p ∈ active f)
  let B := D.filter (fun x => ¬ uniqueAt f c x p)
  let C := fun q : Cell r => univ.filter (fun x : Tup n r => entry x p ∈ active f ∧
      entry x q ∈ active f ∧ c (entry x q) = c (entry x p))
  have hB : 4 * B.card ≤ D.card := by
    let S := univ.erase p
    have sub : B ⊆ S.biUnion C := by
      intro x hx
      obtain ⟨hd, hu⟩ := mem_filter.mp hx
      unfold uniqueAt at hu
      push Not at hu
      obtain ⟨q, hq, he, hne⟩ := hu
      exact mem_biUnion.mpr ⟨q, mem_erase.mpr ⟨hne, mem_univ _⟩,
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd).2, hq, he⟩⟩
    apply Nat.le_of_mul_le_mul_left (c := r^2) _ (by positivity)
    calc
      _ = 4 * r^2 * B.card := by ring
      _ ≤ 4 * r^2 * (∑ q ∈ S, (C q).card) :=
        Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
      _ = ∑ q ∈ S, 4 * r^2 * (C q).card := times_sum _ _ _
      _ ≤ ∑ _q ∈ S, D.card := sum_le_sum fun q hq =>
        collision_count hn f c hs p q (mem_erase.mp hq).1.symm
      _ = S.card * D.card := sum_const_nat (fun _ _ => rfl)
      _ ≤ r^2 * D.card := by
        apply Nat.mul_le_mul_right
        simpa [Cell, Fintype.card_prod, pow_two] using (card_le_univ S)
  let U := D.filter (fun x => uniqueAt f c x p ∧ uniqueAt f c (flipAt f x p) p)
  have sub : D ⊆ U ∪ (B ∪ B.image (fun x => flipAt f x p)) := by
    intro x hx
    by_cases h : uniqueAt f c x p
    · by_cases h' : uniqueAt f c (flipAt f x p) p
      · exact mem_union_left _ (mem_filter.mpr ⟨hx, h, h'⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
          ⟨flipAt f x p, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
            flip_active f hf x p (mem_filter.mp hx).2⟩, h'⟩, flip_inv f hf x p⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hx, h⟩))
  have hD : D.card ≤ 2 * U.card := by
    have hh := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _))
    omega
  have hi : U.card ≤ ((good f c r).filter (fun e => e.2 = p)).card := by
    apply card_le_card_of_injOn (fun x => (x,p))
    · intro x hx
      obtain ⟨hd, hu⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd).2, hu⟩, rfl⟩
    · intro x _ y _ h
      exact (Prod.mk.inj h).1
  rw [← active_count f p, mul_comm 2 (n^2), mul_assoc]
  exact Nat.mul_le_mul_left _ (hD.trans (Nat.mul_le_mul_left _ hi))

theorem _root_.solution {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (A B : Fin n → ℤ) (f : Cell n → Cell n) (hf : Function.Involutive f)
    (hv : ∀ e ∈ active f, val A B e ≠ val A B (f e))
    (hs : sparse f (color A B f) r) :
    r * (active f).card ≤ 16 * n^2 * Nat.clog 2 n := by
  classical
  let T := Fintype.card (Tup n r)
  let G := good f (color A B f) r
  have hcard : T = n^r * n^r := by simp [T, Fintype.card_prod]
  have hlog : Nat.clog 2 T ≤ Nat.clog 2 n * r + Nat.clog 2 n * r := by
    apply Nat.clog_le_of_le_pow
    rw [hcard, pow_add, pow_mul]
    have h := Nat.pow_le_pow_left (Nat.le_pow_clog (b := 2) (by decide) n) r
    exact Nat.mul_le_mul h h
  have ht : 0 < T := by rw [hcard]; positivity
  apply Nat.le_of_mul_le_mul_left (c := r * T) _ (by positivity)
  calc
    _ = ∑ _p : Cell r, T * (active f).card := by
      rw [sum_const_nat (m := T * (active f).card) (fun _ _ => rfl)]
      simp [Cell, Fintype.card_prod]; ring
    _ ≤ ∑ p : Cell r, (2 * n^2) * (G.filter (fun e => e.2 = p)).card :=
      sum_le_sum fun p _ => half_remains hn hr f hf _ hs p
    _ = (2 * n^2) * G.card := by
      rw [← times_sum]
      exact congrArg _ (card_eq_sum_card_fiberwise (s := G) (f := Prod.snd)
        (t := univ) (fun _ _ => mem_univ _)).symm
    _ ≤ (2 * n^2) * (4 * T * (Nat.clog 2 n * r + Nat.clog 2 n * r)) :=
      Nat.mul_le_mul_left _ ((good_bound A B f hf hv r).trans (Nat.mul_le_mul_left _ hlog))
    _ = _ := by ring
end XYSort
