-- Prove2me | solution 1 for ModPHammingCapacity.walsh_hadamard_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:17:51.181513+00:00
-- url     : https://prove2.me/submissions/505db22f-214f-49b9-b3c8-cd4c55064bfb

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
import Theorems.hex_65.hex_01.Thm_ModPHammingCapacity_sumBoolVec_mul_left
import Theorems.hex_51.hex_79.Thm_ModPHammingCapacity_walshSign_cons

open ModPHammingCapacity

theorem solution : ∀ (n : Nat) (u v : Fin n → Bool),
    sumBoolVec (fun x => walshSign u x * walshSign v x) =
      if u = v then ((2 ^ n : Nat) : Int) else 0
  | 0, u, v => by
      have huv : u = v := funext (fun i => Fin.elim0 i)
      simp only [huv, ↓reduceIte, sumBoolVec, walshSign, dotCountVec]
      rfl
  | n + 1, u, v => by
      simp only [sumBoolVec]
      let u0 := u ⟨0, Nat.zero_lt_succ n⟩
      let v0 := v ⟨0, Nat.zero_lt_succ n⟩
      let u' : Fin n → Bool := fun i => u i.succ
      let v' : Fin n → Bool := fun i => v i.succ
      have hfalse : sumBoolVec (fun tail => walshSign u (finCons false tail) * walshSign v (finCons false tail)) =
          sumBoolVec (fun tail => walshSign u' tail * walshSign v' tail) := by
        congr 1; funext tail
        rw [walshSign_cons, walshSign_cons]
        simp [u', v']
      have htrue : sumBoolVec (fun tail => walshSign u (finCons true tail) * walshSign v (finCons true tail)) =
          (if u0 = v0 then (1 : Int) else -1) *
          sumBoolVec (fun tail => walshSign u' tail * walshSign v' tail) := by
        rw [← sumBoolVec_mul_left]
        congr 1; funext tail
        rw [walshSign_cons, walshSign_cons]
        change (if u0 && true then (-1 : Int) else 1) * walshSign u' tail *
               ((if v0 && true then (-1 : Int) else 1) * walshSign v' tail) =
               (if u0 = v0 then (1 : Int) else -1) * (walshSign u' tail * walshSign v' tail)
        cases u0 <;> cases v0 <;> simp [Int.mul_neg, Int.neg_mul]
      rw [hfalse, htrue, solution n u' v']
      by_cases h0 : u0 = v0
      · simp only [h0, ↓reduceIte, Int.one_mul]
        by_cases ht : u' = v'
        · have huv : u = v := by
            funext i
            cases i with
            | mk k hk =>
                cases k with
                | zero => exact h0
                | succ k' => exact congrFun ht ⟨k', Nat.lt_of_succ_lt_succ hk⟩
          simp only [ht, huv, ↓reduceIte, Nat.pow_succ, Nat.mul_two, Int.natCast_add]
        · have huv : u ≠ v := fun h => ht (funext (fun j => congrFun h j.succ))
          simp only [ht, huv, ↓reduceIte, Int.add_zero]
      · have huv : u ≠ v := fun h => h0 (congrFun h ⟨0, Nat.zero_lt_succ n⟩)
        simp only [h0, huv, ↓reduceIte]
        by_cases ht : u' = v'
        · simp only [ht, ↓reduceIte]; omega
        · simp only [ht, ↓reduceIte]; omega
