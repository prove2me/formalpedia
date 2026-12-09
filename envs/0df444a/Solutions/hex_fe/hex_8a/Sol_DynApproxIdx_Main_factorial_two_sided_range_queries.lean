-- Prove2me | solution 1 for DynApproxIdx.Main.factorial_two_sided_range_queries
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:51:12.183805+00:00
-- url     : https://prove2.me/submissions/42ef222a-b5ff-4bc1-bdf5-c8c9b3fea339

import Definitions.hex_01.hex_a3.Def_DynApproxIdx_Main_TwoSidedRangeJobs
import Theorems.hex_cc.hex_49.Thm_DynApproxIdx_Main_factorial_errata_query_tree_bound
open DynApproxIdx.Main ErrataDivergence ErrataBuckets TerminalPairs SubstitutionCoordinates IndexedErrata NestingEdits NestingSubstitutions ErrataQueryWork ErrataRankCharge TwoSidedRangeJobs

private theorem axis_length (mode : Bool) (k m : ℕ) (xs : List Entry) (p : Word) (L : ℕ)
    (hk : k≤L) (hr : rank xs.length ≤ L) : (axis mode k m xs p).length*k.factorial ≤ (108*L)^k := by
  obtain ⟨len,_,cnt⟩ := factorial_errata_query_tree_bound mode k p xs L hk hr
  rw [mul_pow]
  apply le_trans _ cnt
  apply Nat.mul_le_mul_right
  cases mode <;> simpa [axis,windows,windowsH] using len

private theorem pair_length (i : ℕ) (as bs : List Window) :
    (as.flatMap (fun a => bs.map (fun b => (i,a,b)))).length=as.length*bs.length := by
  induction as with
  | nil => simp
  | cons a as ih => simp [ih,Nat.succ_mul,Nat.add_comm]

private theorem list_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum=∑ i ∈ Finset.range n,f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,ih,Finset.sum_range_succ]

theorem solution (substitutions : Bool) (k m : ℕ) (p q : Word) (xs ys : List Entry) (L : ℕ)
    (hk : k≤L) (hx : rank xs.length ≤ L) (hy : rank ys.length ≤ L) :
    (∀ i a b, (i,a,b)∈rectangles substitutions k m p q xs ys ↔
      i≤k ∧ a∈axis substitutions i m xs p ∧ b∈axis substitutions (k-i) m ys q) ∧
    (rectangles substitutions k m p q xs ys).length * k.factorial ≤ 216^k * L^k := by
  refine ⟨?_,?_⟩
  · intro i a b
    simp only [rectangles,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq]
    constructor
    · rintro ⟨j,hj,A,hA,B,hB,rfl,rfl,rfl⟩;exact ⟨by omega,hA,hB⟩
    · rintro ⟨h,ha,hb⟩;exact ⟨i,by omega,a,ha,b,hb,rfl,rfl,rfl⟩
  let f := fun i => (axis substitutions i m xs p).length*(axis substitutions (k-i) m ys q).length
  have length_eq : (rectangles substitutions k m p q xs ys).length=∑ i∈Finset.range (k+1),f i := by
    simp [rectangles,List.length_flatMap,pair_length,f,list_sum]
  rw [length_eq,Finset.sum_mul]
  let Z := 108*L
  have per (i : ℕ) (hi : i≤k) : f i*k.factorial ≤ k.choose i * Z^k := by
    have a := axis_length substitutions i m xs p L (by omega) hx
    have b := axis_length substitutions (k-i) m ys q L (by omega) hy
    rw [←Nat.choose_mul_factorial_mul_factorial hi]
    have pow : Z^i*Z^(k-i)=Z^k := by rw [←pow_add,show i+(k-i)=k by omega]
    have h := Nat.mul_le_mul_left (k.choose i) (Nat.mul_le_mul a b)
    change _ ≤ k.choose i*(Z^i*Z^(k-i)) at h
    rw [pow] at h
    exact (by simpa only [f,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h)
  calc
    _ ≤ ∑ i∈Finset.range (k+1),k.choose i * Z^k := Finset.sum_le_sum (fun i hi => per i (by have := Finset.mem_range.mp hi;omega))
    _ = 2^k * Z^k := by rw [←Finset.sum_mul,Nat.sum_range_choose]
    _ = _ := by dsimp [Z];rw [←mul_pow,←mul_pow];congr 1;ring
