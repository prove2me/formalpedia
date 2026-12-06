-- Prove2me | solution 1 for ssc_d1_visit_budget_sum
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:35.717333+00:00
-- url     : https://prove2.me/submissions/4cf8c189-147d-400b-84be-30c0a69b512a

import Definitions.hex_d6.hex_39.Def_SscModeEnumeration
import Theorems.hex_18.hex_5b.Thm_ssc_d1_enumerate_modes
import Theorems.hex_ed.hex_3a.Thm_ssc_d1_stream_modes
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
private theorem weighted (n : ℕ) (w x : Fin n → ℕ) :
    Ssc.D1.exponentCost (List.ofFn w) (List.ofFn x) = Finset.univ.sum (fun i => (w i+1)*x i) := by
  unfold Ssc.D1.exponentCost
  rw [← Fin.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getElem_zipWith]

private theorem foldTotal {R : Type} [AddCommMonoid R] (f : List ℕ → R) (xs : List (List ℕ)) (a : R) :
    xs.foldl (fun z x => z+f x) a = a+(xs.map f).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih,add_assoc]

theorem solution {R : Type} [AddCommMonoid R] {n p : ℕ} (hp : 0 < p) (tiers : Fin n → ℕ)
    (f : List ℕ → R) :
    Ssc.D1.visitExponents (fun a xs => a + f xs) (List.ofFn tiers) (p-1) [] 0 =
      (Finset.univ.filter (fun x : Fin n → Fin (p+1) =>
        Finset.univ.sum (fun i => (tiers i+1)*(x i).val) < p)).sum
        (fun x => f (List.ofFn (fun i => (x i).val))) := by
  classical
  let ts := List.ofFn tiers
  let words := Ssc.D1.exponentLists ts (p-1)
  let valid := Finset.univ.filter (fun x : Fin n → Fin (p+1) =>
    Finset.univ.sum (fun i => (tiers i+1)*(x i).val) < p)
  let spell := fun x : Fin n → Fin (p+1) => List.ofFn (fun i => (x i).val)
  obtain ⟨members, unique⟩ := ssc_d1_enumerate_modes ts (p-1)
  rw [ssc_d1_stream_modes]
  simp only [List.reverse_nil,List.nil_append,foldTotal,zero_add]
  change (words.map f).sum = valid.sum (fun x => f (spell x))
  rw [← List.sum_toFinset f unique]
  symm
  apply Finset.sum_bij (fun x _ => spell x)
  · intro x hx
    apply List.mem_toFinset.mpr
    apply (members _).mpr
    refine ⟨by simp [spell,ts],?_⟩
    have mx := (Finset.mem_filter.mp hx).2
    change Ssc.D1.exponentCost (List.ofFn tiers) (List.ofFn _) ≤ p-1
    rw [weighted]
    omega
  · intro x hx y hy eq
    funext i
    apply Fin.ext
    have same := congrArg (fun xs : List ℕ => xs[i.val]?) eq
    simpa [spell,i.isLt] using same
  · intro xs hxs
    have ⟨len,ok⟩ := (members xs).mp (List.mem_toFinset.mp hxs)
    have len' : xs.length = n := by simpa [ts] using len
    let vals := fun i : Fin n => xs[i.val]'(len'.symm ▸ i.isLt)
    have word : List.ofFn vals = xs := by
      apply List.ext_getElem
      · simp [len']
      · intro i h₁ h₂; simp [vals]
    have bound : Finset.univ.sum (fun i => (tiers i+1)*vals i) ≤ p-1 := by
      rw [← weighted,word]; exact ok
    have small (i : Fin n) : vals i < p+1 := by
      have term := Finset.single_le_sum (f := fun i => (tiers i+1)*vals i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      exact ((Nat.le_mul_of_pos_left (vals i) (Nat.succ_pos (tiers i))).trans
        (term.trans bound)).trans_lt (by omega)
    let x := fun i : Fin n => (⟨vals i,small i⟩ : Fin (p+1))
    refine ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,word⟩
    change Finset.univ.sum (fun i => (tiers i+1)*vals i) < p
    omega
  · intros; rfl
