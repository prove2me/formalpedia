-- Prove2me | solution 1 for P04B_path_budgeted_ordered_tree_capacity
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-06T17:05:20.233575+00:00
-- url     : https://prove2.me/submissions/e9e0e89d-8960-4616-814a-2db6b2b40cbb

import Definitions.hex_cc.hex_92.Def_P04B_PathBudgetedAdaptiveTree
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace P04BCapacity

theorem BudgetVector.product_le_capacity {r q : Nat}
    (v : BudgetVector r q) : v.product ≤ allocationCapacity r q := by
  induction v with
  | done => simp [BudgetVector.product, allocationCapacity]
  | @spend r q b rest ih =>
      calc
        (b.val + 1) * rest.product
            ≤ (b.val + 1) * allocationCapacity r (q - b.val) :=
              Nat.mul_le_mul_left _ ih
        _ ≤ allocationCapacity (r + 1) q := by
          simpa [allocationCapacity] using
            (Finset.le_sup (s := Finset.range (q + 1))
              (f := fun n => (n + 1) * allocationCapacity r (q - n))
              (b := b.val) (Finset.mem_range.mpr b.isLt))

theorem BudgetVector.total_le {r q : Nat} (v : BudgetVector r q) :
    v.total ≤ q := by
  induction v with
  | done => simp [BudgetVector.total]
  | @spend r q b rest ih =>
      have hb : b.val ≤ q := Nat.lt_succ_iff.mp b.isLt
      have hrest : rest.total ≤ q - b.val := ih
      simp only [BudgetVector.total]
      omega

theorem BudgetVector.exists_product_eq_capacity (r q : Nat) :
    ∃ v : BudgetVector r q, v.product = allocationCapacity r q := by
  induction r generalizing q with
  | zero =>
      exact ⟨.done, by simp [BudgetVector.product, allocationCapacity]⟩
  | succ r ih =>
      let choices := Finset.range (q + 1)
      let value := fun b => (b + 1) * allocationCapacity r (q - b)
      have hne : choices.Nonempty := ⟨0, by simp [choices]⟩
      obtain ⟨b, hb, hsup⟩ := Finset.exists_mem_eq_sup choices hne value
      obtain ⟨rest, hrest⟩ := ih (q - b)
      let first : Fin (q + 1) := ⟨b, Finset.mem_range.mp hb⟩
      refine ⟨.spend first rest, ?_⟩
      change (b + 1) * rest.product =
        (Finset.range (q + 1)).sup
          (fun n => (n + 1) * allocationCapacity r (q - n))
      rw [hrest]
      simpa [value] using hsup.symm

theorem PrefixTree.exists_leafCount_eq_capacity (r q : Nat) :
    ∃ tree : PrefixTree r q, tree.leafCount = allocationCapacity r q := by
  induction r generalizing q with
  | zero =>
      exact ⟨.leaf, by simp [PrefixTree.leafCount, allocationCapacity]⟩
  | succ r ih =>
      let choices := Finset.range (q + 1)
      let value := fun b => (b + 1) * allocationCapacity r (q - b)
      have hne : choices.Nonempty := ⟨0, by simp [choices]⟩
      obtain ⟨b, hb, hsup⟩ := Finset.exists_mem_eq_sup choices hne value
      obtain ⟨child, hchild⟩ := ih (q - b)
      let first : Fin (q + 1) := ⟨b, Finset.mem_range.mp hb⟩
      refine ⟨.query first (fun _ => child), ?_⟩
      change Finset.univ.sum
        (fun _a : Fin (b + 1) => child.leafCount) = allocationCapacity (r + 1) q
      calc
        Finset.univ.sum (fun _a : Fin (b + 1) => child.leafCount)
            = (b + 1) * allocationCapacity r (q - b) := by simp [hchild]
        _ = allocationCapacity (r + 1) q := by
              simpa [allocationCapacity, value] using hsup.symm

theorem BudgetVector.values_sum_le {r q : Nat} (v : BudgetVector r q) :
    v.values.sum ≤ q := by
  induction v with
  | done => simp [BudgetVector.values]
  | @spend r q b rest ih =>
      have hb : b.val ≤ q := Nat.le_of_lt_succ b.isLt
      simp only [BudgetVector.values, List.sum_cons]
      omega

theorem BudgetVector.product_eq_values_product {r q : Nat}
    (v : BudgetVector r q) :
    v.product = (v.values.map (fun b => b + 1)).prod := by
  induction v with
  | done => simp [BudgetVector.product, BudgetVector.values]
  | @spend r q b rest ih =>
      simp [BudgetVector.product, BudgetVector.values, ih]

def BudgetVector.ofList (q : Nat) :
    (values : List Nat) → values.sum ≤ q → BudgetVector values.length q
  | [], _ => .done
  | b :: values, h =>
      have hb : b ≤ q := by simp [List.sum_cons] at h; omega
      have htail : values.sum ≤ q - b := by
        simp [List.sum_cons] at h
        omega
      .spend ⟨b, Nat.lt_succ_of_le hb⟩ (BudgetVector.ofList (q - b) values htail)

theorem BudgetVector.values_ofList (q : Nat) (values : List Nat)
    (h : values.sum ≤ q) :
    (BudgetVector.ofList q values h).values = values := by
  induction values generalizing q with
  | nil => rfl
  | cons b values ih =>
      have htail : values.sum ≤ q - b := by
        simp [List.sum_cons] at h
        omega
      simp only [BudgetVector.ofList, BudgetVector.values]
      rw [ih (q - b) htail]

theorem BudgetVector.values_length {r q : Nat} (v : BudgetVector r q) :
    v.values.length = r := by
  induction v with
  | done => rfl
  | @spend r q b rest ih => simp [BudgetVector.values, ih]

theorem allocationCapacity_pos (r q : Nat) :
    1 ≤ allocationCapacity r q := by
  induction r with
  | zero => simp [allocationCapacity]
  | succ r ih =>
      have hmem : 0 ∈ Finset.range (q + 1) := by simp
      calc
        1 ≤ allocationCapacity r q := ih
        _ = (0 + 1) * allocationCapacity r (q - 0) := by simp
        _ ≤ allocationCapacity (r + 1) q := by
          simpa [allocationCapacity, Nat.sub_zero] using
            (Finset.le_sup (s := Finset.range (q + 1))
              (f := fun b => (b + 1) * allocationCapacity r (q - b))
              (b := 0) hmem)

theorem PrefixTree.leafCount_le_capacity {r q : Nat}
    (tree : PrefixTree r q) : tree.leafCount ≤ allocationCapacity r q := by
  induction tree with
  | leaf => simpa [PrefixTree.leafCount] using allocationCapacity_pos _ _
  | @query r q b children ih =>
      change Finset.univ.sum
        (fun a : Fin (b.val + 1) => PrefixTree.leafCount (children a)) ≤ _
      calc
        Finset.univ.sum
            (fun a : Fin (b.val + 1) => PrefixTree.leafCount (children a))
            ≤ Finset.univ.sum
                (fun _a : Fin (b.val + 1) => allocationCapacity r (q - b.val)) := by
                  apply Finset.sum_le_sum
                  intro a ha
                  exact ih a
        _ = (b.val + 1) * allocationCapacity r (q - b.val) := by simp
        _ ≤ allocationCapacity (r + 1) q := by
          simpa [allocationCapacity] using
            (Finset.le_sup (s := Finset.range (q + 1))
              (f := fun n => (n + 1) * allocationCapacity r (q - n))
              (b := b.val) (Finset.mem_range.mpr b.isLt))

theorem allocation_product_le_capacity (r q : Nat) (values : List Nat)
    (hlen : values.length = r) (hbudget : values.sum ≤ q) :
    (values.map (fun b => b + 1)).prod ≤ allocationCapacity r q := by
  let v := BudgetVector.ofList q values hbudget
  have hv : v.values = values := BudgetVector.values_ofList q values hbudget
  have hr : v.product = (v.values.map (fun b => b + 1)).prod :=
    BudgetVector.product_eq_values_product v
  rw [← hv, ← hr]
  simpa [v, hlen] using BudgetVector.product_le_capacity v

theorem exists_allocation_attaining_capacity (r q : Nat) :
    ∃ values : List Nat,
      values.length = r ∧ values.sum ≤ q ∧
      (values.map (fun b => b + 1)).prod = allocationCapacity r q := by
  obtain ⟨v, hv⟩ := BudgetVector.exists_product_eq_capacity r q
  refine ⟨v.values, BudgetVector.values_length v, BudgetVector.values_sum_le v, ?_⟩
  rw [← BudgetVector.product_eq_values_product v, hv]

/-- Maximum leaf capacity of every path-budgeted, ordered `(b+1)`-branch tree
is exactly the maximum fixed-schedule product over `r` rounds and total budget
at most `q`; both maxima are characterized by a universal upper bound and an
attaining witness. -/
theorem solution (r q : Nat) :
    (∀ tree : PrefixTree r q,
      tree.leafCount ≤ allocationCapacity r q) ∧
    (∃ tree : PrefixTree r q,
      tree.leafCount = allocationCapacity r q) ∧
    (∀ values : List Nat, values.length = r → values.sum ≤ q →
      (values.map (fun b => b + 1)).prod ≤ allocationCapacity r q) ∧
    (∃ values : List Nat,
      values.length = r ∧ values.sum ≤ q ∧
      (values.map (fun b => b + 1)).prod = allocationCapacity r q) := by
  exact ⟨PrefixTree.leafCount_le_capacity,
    PrefixTree.exists_leafCount_eq_capacity r q,
    allocation_product_le_capacity r q,
    exists_allocation_attaining_capacity r q⟩

end P04BCapacity

theorem solution (r q : Nat) :
    (∀ tree : P04BCapacity.PrefixTree r q,
      tree.leafCount ≤ P04BCapacity.allocationCapacity r q) ∧
    (∃ tree : P04BCapacity.PrefixTree r q,
      tree.leafCount = P04BCapacity.allocationCapacity r q) ∧
    (∀ values : List Nat, values.length = r → values.sum ≤ q →
      (values.map (fun b => b + 1)).prod ≤ P04BCapacity.allocationCapacity r q) ∧
    (∃ values : List Nat,
      values.length = r ∧ values.sum ≤ q ∧
      (values.map (fun b => b + 1)).prod = P04BCapacity.allocationCapacity r q) :=
  P04BCapacity.solution r q
