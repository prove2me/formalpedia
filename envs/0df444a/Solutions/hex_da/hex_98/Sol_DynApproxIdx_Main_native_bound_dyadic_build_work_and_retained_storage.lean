-- Prove2me | solution 1 for DynApproxIdx.Main.native_bound_dyadic_build_work_and_retained_storage
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:57:05.9917+00:00
-- url     : https://prove2.me/submissions/34fcba90-3998-4e66-8ca2-2ebe61cdbd50

import Definitions.hex_96.hex_f0.Def_DynApproxIdx_Main_DyadicBuildBudget

open DynApproxIdx.Main.DyadicBuildBudget

theorem solution : DynApproxIdx.Main.DyadicBuildBudget.Spec := by
  refine ⟨?_,?_,?_,?_⟩
  · intro n levels per charge bound
    have levelBound (l : ℕ) (h : l<levels) :
        (∑j∈Finset.range (created n l),charge l j)≤per*n := by
      calc
        _ ≤ ∑j∈Finset.range (created n l),per*2^l :=
          Finset.sum_le_sum (fun j hj=>bound l h j (Finset.mem_range.mp hj))
        _ = created n l*(per*2^l) := by simp
        _ = per*((n/2^l)*2^l) := by unfold created;ring
        _ ≤ per*n := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    calc
      total n levels charge ≤ ∑i∈Finset.range levels,per*n :=
        Finset.sum_le_sum (fun i h=>levelBound i (Finset.mem_range.mp h))
      _ = _ := by simp [Nat.mul_comm]
  · intro n level block
    have power : 0<2^level := by positivity
    unfold created
    rw [←Nat.succ_le_iff,Nat.le_div_iff_mul_le power]
  · intro work quantum level block n fit phase
    have extra : 2^level≤n-(block+1)*2^level := by
      rw [show (block+2)*2^level=(block+1)*2^level+2^level by ring] at phase
      omega
    exact Nat.sub_eq_zero_of_le (fit.trans (Nat.mul_le_mul_left _ extra))
  · intro work quantum ticks
    unfold remaining
    rw [Nat.mul_one,Nat.mul_succ,Nat.sub_sub]
