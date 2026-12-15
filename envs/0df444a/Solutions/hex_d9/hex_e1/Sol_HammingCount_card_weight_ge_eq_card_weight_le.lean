-- Prove2me | solution 1 for HammingCount.card_weight_ge_eq_card_weight_le
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:11:18.162803+00:00
-- url     : https://prove2.me/submissions/523a763a-89a6-451b-ac0f-97511e52a46b

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic

open QAlgorithms Finset

noncomputable section

/-- Complementing every bit maps strings of weight `≤ m` onto strings of weight `≥ n - m`. -/
theorem card_weight_ge (n m : ℕ) (hm : m ≤ n) :
    ((Finset.univ : Finset (Qubits n)).filter fun x => n - m ≤ hammingWeight x).card
      = ((Finset.univ : Finset (Qubits n)).filter fun x => hammingWeight x ≤ m).card := by
  classical
  have hw : ∀ x : Qubits n, hammingWeight (fun i => !x i) + hammingWeight x = n := by
    intro x
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i => x i = true)
    simp only [hammingWeight]
    have h2 : ((Finset.univ : Finset (Fin n)).filter fun i => (fun i => !x i) i = true)
        = (Finset.univ : Finset (Fin n)).filter fun i => ¬ (x i = true) := by
      refine Finset.filter_congr fun i _ => ?_
      cases hx : x i <;> simp [hx]
    rw [h2]
    simpa [Finset.card_univ, Nat.add_comm] using this
  refine Finset.card_bij (fun x _ => fun i => !x i) ?_ ?_ ?_
  · intro x hx
    have hx' := Finset.mem_filter.mp hx
    have := hw x
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  · intro x hx y hy hxy
    funext i
    have := congrFun hxy i
    cases hxi : x i <;> cases hyi : y i <;> simp [hxi, hyi] at this ⊢
  · intro y hy
    have hy' := Finset.mem_filter.mp hy
    refine ⟨fun i => !y i, ?_, ?_⟩
    · have := hw y
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · funext i; cases hyi : y i <;> simp [hyi]



theorem solution (n m : ℕ) (hm : m ≤ n) :
    ((Finset.univ : Finset (Qubits n)).filter fun x => n - m ≤ hammingWeight x).card
      = ((Finset.univ : Finset (Qubits n)).filter fun x => hammingWeight x ≤ m).card :=
  card_weight_ge n m hm

end
