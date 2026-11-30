-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.delayedMeshDiscountGeometricBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:45:24.470885+00:00
-- url     : https://prove2.me/submissions/7172d911-921b-47cc-bd06-25854c193476

import Mathlib
open Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution
    (x : Nat → WithTop NNReal) (d : NNReal) (hd : 0 < d)
    (hstep : ∀ i, x i + (d : WithTop NNReal) ≤ x (i+1)) :
    let D (i : Nat) : Real := if x i = ⊤ then 0 else Real.exp (-(((x i).untopD 0 : NNReal) : Real))
    (∀ i, 0 ≤ D i ∧ D i ≤ (Real.exp (-(d : Real)))^i) ∧
    Summable D ∧
    ∀ t : NNReal, Summable (fun i => if x i ≤ (t : WithTop NNReal) then D i else 0) ∧
      0 ≤ (∑' i, if x i ≤ (t : WithTop NNReal) then D i else 0) ∧
      (∑' i, if x i ≤ (t : WithTop NNReal) then D i else 0) ≤ ∑' i, D i := by
  classical
  let D (i : Nat) : Real := if x i = ⊤ then 0 else Real.exp (-(((x i).untopD 0 : NNReal) : Real))
  have hbound (i : Nat) : (((i : NNReal) * d : NNReal) : WithTop NNReal) ≤ x i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul,WithTop.coe_add]
      exact (add_le_add_left ih _).trans (hstep i)
  have hD (i : Nat) : 0 ≤ D i ∧ D i ≤ (Real.exp (-(d : Real)))^i := by
    by_cases h : x i = ⊤
    · simp [D,h,Real.exp_nonneg]
    · obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp h
      have hle := WithTop.coe_le_coe.mp ((hbound i).trans_eq hv.symm)
      have hl : (i : Real)*(d : Real) ≤ (v : Real) := by exact_mod_cast hle
      simp only [D,h,if_false,← hv,WithTop.untopD_coe]
      constructor
      · positivity
      · rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        linarith
  have hsum : Summable D := Summable.of_nonneg_of_le (fun i => (hD i).1)
    (fun i => (hD i).2) (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by exact_mod_cast neg_lt_zero.mpr hd)))
  refine ⟨hD,hsum,?_⟩
  intro t
  let f (i : Nat) := if x i ≤ (t : WithTop NNReal) then D i else 0
  have hfn (i : Nat) : 0 ≤ f i := by
    unfold f
    split
    · exact (hD i).1
    · exact le_rfl
  have hfl (i : Nat) : f i ≤ D i := by
    unfold f
    split
    · exact le_rfl
    · exact (hD i).1
  have hfs : Summable f := Summable.of_nonneg_of_le hfn hfl hsum
  exact ⟨hfs,tsum_nonneg hfn,hfs.tsum_le_tsum hfl hsum⟩
