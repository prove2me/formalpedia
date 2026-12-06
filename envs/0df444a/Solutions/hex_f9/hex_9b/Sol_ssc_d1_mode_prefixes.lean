-- Prove2me | solution 1 for ssc_d1_mode_prefixes
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:28.317072+00:00
-- url     : https://prove2.me/submissions/2a07a04d-ab22-4763-87eb-9cfb008c0f14

import Definitions.hex_d6.hex_39.Def_SscModeEnumeration
import Mathlib.Algebra.Ring.Nat
import Theorems.hex_18.hex_5b.Thm_ssc_d1_enumerate_modes
private theorem zeroCost (ts : List ℕ) :
    Ssc.D1.exponentCost ts (List.replicate ts.length 0) = 0 := by
  induction ts with
  | nil => rfl
  | cons w ws ih =>
    change (w+1)*0 + Ssc.D1.exponentCost ws (List.replicate ws.length 0) = 0
    simp [ih]

private theorem nonemptyTuples (ts : List ℕ) (b : ℕ) :
    0 < (Ssc.D1.exponentLists ts b).length := by
  have member := ((ssc_d1_enumerate_modes ts b).1 (List.replicate ts.length 0)).mpr
    ⟨List.length_replicate, by simp [zeroCost]⟩
  exact List.length_pos_of_mem member

private theorem sumBound (xs : List ℕ) (f g : ℕ → ℕ) (bound : ∀ x, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => exact Nat.add_le_add (bound x) ih

theorem solution (tiers : List ℕ) (budget : ℕ) :
    Ssc.D1.prefixCount tiers budget ≤
      (tiers.length+1)*(Ssc.D1.exponentLists tiers budget).length := by
  induction tiers generalizing budget with
  | nil => simp [Ssc.D1.prefixCount,Ssc.D1.exponentLists]
  | cons j rest ih =>
    let xs := List.range (budget/(j+1)+1)
    let next := fun x => budget-(j+1)*x
    let leaves := fun x => (Ssc.D1.exponentLists rest (next x)).length
    have count : (Ssc.D1.exponentLists (j::rest) budget).length = (xs.map leaves).sum := by
      simp [Ssc.D1.exponentLists, xs, next, leaves]
    have positive := nonemptyTuples (j::rest) budget
    rw [count] at positive ⊢
    change 1+(xs.map (fun x => Ssc.D1.prefixCount rest (next x))).sum ≤
      (rest.length+1+1)*(xs.map leaves).sum
    have children := sumBound xs _ _ (fun x => ih (next x))
    change _ ≤ (xs.map (fun x => (rest.length+1)*leaves x)).sum at children
    rw [List.sum_map_mul_left xs leaves (rest.length+1)] at children
    rw [Nat.succ_mul]
    omega
