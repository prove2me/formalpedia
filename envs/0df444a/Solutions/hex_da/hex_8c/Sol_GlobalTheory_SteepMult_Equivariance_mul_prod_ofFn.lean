-- Prove2me | solution 1 for GlobalTheory.SteepMult.Equivariance.mul_prod_ofFn
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:14:28.249643+00:00
-- url     : https://prove2.me/submissions/339ca6b9-effc-4c02-b83f-b1da9d5c529b

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_93.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationMapEquivariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.Equivariance
theorem solution {A ι : Type} [Ring A] [Algebra ℂ A] [Fintype ι] (X : ι → A) (z : A) (c : ι → ι → ℂ)
    (h : ∀ x, z * X x = X x * z + ∑ y, c y x • X y) (k : ℕ) (g : Fin k → ι) :
    z * (List.ofFn fun i => X (g i)).prod = (List.ofFn fun i => X (g i)).prod * z +
      ∑ i, ∑ y, c y (g i) • (List.ofFn fun j => X (Function.update g i y j)).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : ∀ (i : Fin k) (y : ι) (j : Fin k), Function.update g i.succ y j.succ =
        Function.update (fun j : Fin k => g j.succ) i y j := by
      intro i y j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj, Function.update_of_ne (fun h' => hj (Fin.succ_injective _ h'))]
    have e0 : ∀ (y : ι) (j : Fin k), Function.update g 0 y j.succ = g j.succ := fun y j =>
      Function.update_of_ne (Fin.succ_ne_zero j) _ _
    have e1 : ∀ (i : Fin k) (y : ι), Function.update g i.succ y 0 = g 0 := fun i y =>
      Function.update_of_ne (Fin.succ_ne_zero i).symm _ _
    rw [Fin.sum_univ_succ]
    simp only [List.ofFn_succ, List.prod_cons, e, e0, e1, Function.update_self]
    rw [← mul_assoc, h, add_mul, mul_assoc, ih (fun j => g j.succ), mul_add, Finset.sum_mul, Finset.mul_sum]
    simp only [Finset.mul_sum, mul_smul_comm, smul_mul_assoc, mul_assoc]
    abel
