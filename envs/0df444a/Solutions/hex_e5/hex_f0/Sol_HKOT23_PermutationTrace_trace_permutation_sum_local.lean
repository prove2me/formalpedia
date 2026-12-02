-- Prove2me | solution 1 for HKOT23.PermutationTrace.trace_permutation_sum_local
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:38:16.982024+00:00
-- url     : https://prove2.me/submissions/92934331-ef52-49ab-9fb9-646da3c56694

import Definitions.hex_f1.hex_8d.Def_HKOT23Verified_HKOT23PermutationTraceRecurrence
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Mathlib
section
set_option autoImplicit false

namespace HKOT23.PermutationTrace
open IncoherentPurity.Adaptive (permutationOp)
attribute [local instance] Classical.propDecidable Classical.decEq



theorem permutation_diag_fixed {d r : ℕ} (π : Equiv.Perm (Fin r)) (w : Fin r → Fin d) :
    permutationOp d r π w w=if FixedWord π w then (1:ℂ) else 0 := by
  classical
  have he : w=w ∘ π.symm ↔ FixedWord π w := by
    constructor
    · intro h i
      simpa only [Function.comp_apply,π.symm_apply_apply] using congrFun h (π i)
    · intro h
      funext i
      simpa only [Function.comp_apply,π.apply_symm_apply] using h (π.symm i)
  simp only [permutationOp,he]

theorem trace_eq_fixed_sum {d r : ℕ} (π : Equiv.Perm (Fin r)) :
    (permutationOp d r π).trace=∑ w : Fin r → Fin d,if FixedWord π w then (1:ℂ) else 0 := by
  classical
  simp only [Matrix.trace,Matrix.diag_apply,permutation_diag_fixed]

theorem fixed_cons_zero_iff {d n : ℕ} (π : Equiv.Perm (Fin n)) (h : Fin d) (w : Fin n → Fin d) :
    FixedWord (Equiv.Perm.decomposeFin.symm (0,π)) (Fin.cons h w) ↔ FixedWord π w := by
  constructor
  · intro hf i
    have hi := hf i.succ
    simpa only [Equiv.Perm.decomposeFin_symm_apply_succ,Equiv.swap_self,Equiv.Perm.one_apply,
      Equiv.refl_apply,Fin.cons_succ] using hi
  · intro hf
    intro x
    refine Fin.cases ?_ (fun i => ?_) x
    · simp only [Equiv.Perm.decomposeFin_symm_apply_zero]
    · simpa only [Equiv.Perm.decomposeFin_symm_apply_succ,Equiv.swap_self,Equiv.Perm.one_apply,
        Equiv.refl_apply,Fin.cons_succ] using hf i

theorem fixed_cons_succ_iff {d n : ℕ} (π : Equiv.Perm (Fin n)) (q : Fin n)
    (h : Fin d) (w : Fin n → Fin d) :
    FixedWord (Equiv.Perm.decomposeFin.symm (q.succ,π)) (Fin.cons h w) ↔
      h=w q ∧ FixedWord π w := by
  constructor
  · intro hf
    have hh : h=w q := by
      have h0 := hf 0
      simpa only [Equiv.Perm.decomposeFin_symm_apply_zero,Fin.cons_zero,Fin.cons_succ] using h0.symm
    refine ⟨hh,fun i => ?_⟩
    have hi := hf i.succ
    by_cases he : π i=q
    · simpa only [Equiv.Perm.decomposeFin_symm_apply_succ,he,Equiv.swap_apply_right,
        Fin.cons_zero,Fin.cons_succ,hh] using hi
    · simpa only [Equiv.Perm.decomposeFin_symm_apply_succ,
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun hx => he (Fin.succ_inj.mp hx)),
        Fin.cons_succ] using hi
  · rintro ⟨hh,hf⟩ x
    refine Fin.cases ?_ (fun i => ?_) x
    · simpa only [Equiv.Perm.decomposeFin_symm_apply_zero,Fin.cons_zero,Fin.cons_succ] using hh.symm
    · by_cases he : π i=q
      · have hi := hf i
        simpa only [Equiv.Perm.decomposeFin_symm_apply_succ,he,Equiv.swap_apply_right,
          Fin.cons_zero,Fin.cons_succ,hh] using hi
      · simpa only [Equiv.Perm.decomposeFin_symm_apply_succ,
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun hx => he (Fin.succ_inj.mp hx)),
          Fin.cons_succ] using hf i

theorem trace_insert_zero (d n : ℕ) (π : Equiv.Perm (Fin n)) :
    (permutationOp d (n+1) (Equiv.Perm.decomposeFin.symm (0,π))).trace=
      (d:ℂ)*(permutationOp d n π).trace := by
  classical
  rw [trace_eq_fixed_sum,trace_eq_fixed_sum]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin d))]
  simp only [Fintype.sum_prod_type,Fin.consEquiv,Equiv.coe_fn_mk,fixed_cons_zero_iff,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (∑ _ : Fin d,(∑ w : Fin n → Fin d,if FixedWord π w then (1:ℂ) else 0))=_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem trace_insert_succ (d n : ℕ) (π : Equiv.Perm (Fin n)) (q : Fin n) :
    (permutationOp d (n+1) (Equiv.Perm.decomposeFin.symm (q.succ,π))).trace=
      (permutationOp d n π).trace := by
  classical
  rw [trace_eq_fixed_sum,trace_eq_fixed_sum]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin d))]
  simp only [Fintype.sum_prod_type,Fin.consEquiv,Equiv.coe_fn_mk,fixed_cons_succ_iff]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : FixedWord π w
  · simp [hw]
  · simp [hw]

/-- Purely combinatorial trace recurrence, with no Haar-moment
certificate or other theorem statement placeholder. -/
theorem trace_sum_succ (d n : ℕ) :
    (∑ π : Equiv.Perm (Fin (n+1)),(permutationOp d (n+1) π).trace)=
      ((d+n:ℕ):ℂ)*(∑ π : Equiv.Perm (Fin n),(permutationOp d n π).trace) := by
  classical
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm,Fintype.sum_prod_type]
  rw [Fin.sum_univ_succ]
  simp_rw [trace_insert_zero,trace_insert_succ]
  simp only [Finset.sum_mul,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add]
  ring



end HKOT23.PermutationTrace

end
set_option autoImplicit false
namespace HKOT23.PermutationTrace
end HKOT23.PermutationTrace
open HKOT23.PermutationTrace
open IncoherentPurity.Adaptive (permutationOp)
attribute [local instance] Classical.propDecidable Classical.decEq
theorem solution (d r : ℕ) :
    (∑ π : Equiv.Perm (Fin r),(permutationOp d r π).trace)=
      ((∏ j : Fin r,((d:ℝ)+(j:ℕ)) : ℝ):ℂ) := by
  classical
  induction r with
  | zero => simp [HKOT23.PermutationTrace.trace_eq_fixed_sum,HKOT23.PermutationTrace.FixedWord]
  | succ r ih =>
    rw [HKOT23.PermutationTrace.trace_sum_succ,ih,Fin.prod_univ_castSucc]
    push_cast
    simp only [Fin.coe_castSucc,Fin.val_last]
    ring
