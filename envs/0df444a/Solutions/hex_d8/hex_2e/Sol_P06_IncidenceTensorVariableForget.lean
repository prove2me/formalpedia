-- Prove2me | solution 1 for P06_IncidenceTensorVariableForget
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T17:21:00.370528+00:00
-- url     : https://prove2.me/submissions/45f33d28-62d9-433d-9337-b73e38ec154c

import Definitions.hex_10.hex_c0.Def_P06_IncidenceTensorVariableForgetModel
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace IncidenceIPS.VariableForgetBridge
open IncidenceIPS IncidenceTreeDP.TensorBridge
variable {R : Type} [CommRing R]

private theorem tensorRepresent_sum {V I : Type} [Fintype V] [DecidableEq V]
    (x : V → R) (s : Finset I) (f : I → TensorState (R := R) V) :
    tensorRepresent x (∑ i ∈ s, f i) = ∑ i ∈ s, tensorRepresent x (f i) := by
  classical
  unfold tensorRepresent
  simp_rw [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private theorem tensorRepresent_scale {V : Type} [Fintype V] [DecidableEq V]
    (x : V → R) (c : R) (A : TensorState (R := R) V) :
    tensorRepresent x (fun q => c * A q) = c * tensorRepresent x A := by
  classical
  unfold tensorRepresent
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  ring

private theorem tensorForget_sum {V I : Type} [Fintype V] [DecidableEq V]
    (xNew : R) (s : Finset I) (f : I → TensorState (R := R) (Sum V Unit)) :
    tensorForgetVariable xNew (∑ i ∈ s, f i) =
      ∑ i ∈ s, tensorForgetVariable xNew (f i) := by
  classical
  funext old
  simp [tensorForgetVariable, Finset.sum_add_distrib, Finset.mul_sum]

private theorem tensorForget_scaled_delta {V : Type} [Fintype V] [DecidableEq V]
    (xNew : R) (q : Sum V Unit → Bool) (c : R) :
    tensorForgetVariable xNew (fun r => if r = q then c else 0) =
      fun old => c * tensorForgetVariable xNew (fun r => if r = q then (1 : R) else 0) old := by
  classical
  funext old
  by_cases h0 : (fun i : Sum V Unit => Sum.elim old (fun _ => false) i) = q <;>
    by_cases h1 : (fun i : Sum V Unit => Sum.elim old (fun _ => true) i) = q <;>
      simp [tensorForgetVariable, h0, h1] <;> ring

/-- The actual variable-forget operation preserves the represented polynomial
for every finite tensor, not merely for individual basis tensors. -/
theorem tensorForgetVariable_evaluation {V : Type} [Fintype V] [DecidableEq V]
    (x : V → R) (xNew : R) (A : TensorState (R := R) (Sum V Unit)) :
    tensorRepresent x (tensorForgetVariable xNew A) =
      tensorRepresent (Sum.elim x (fun _ => xNew)) A := by
  classical
  have expand : A = ∑ q : BasisIndex (Sum V Unit), (fun r => if r = q then A q else 0) := by
    funext r
    simp
  conv_lhs => rw [expand]
  conv_rhs => rw [expand]
  rw [tensorForget_sum, tensorRepresent_sum, tensorRepresent_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [tensorForget_scaled_delta, tensorRepresent_scale,
    tensorForgetVariable_basis_evaluation]
  have hscaled :
      (fun r => if r = q then A q else (0 : R)) =
      (fun r => A q * (if r = q then (1 : R) else 0)) := by
    funext r
    by_cases h : r = q <;> simp [h]
  rw [hscaled, tensorRepresent_scale]


end IncidenceIPS.VariableForgetBridge

open IncidenceIPS

theorem solution {R : Type} [CommRing R]
    {V Key : Type} [Fintype V] [DecidableEq V]
    (x : V → R) (xNew : R) (A : TensorState (R := R) (Sum V Unit))
    (B : TensorState (R := R) V)
    (T : TensorTable (R := R) (Key × Bool) V) (k : Key) :
    tensorRepresent x (tensorForgetVariable xNew A) =
      tensorRepresent (Sum.elim x (fun _ => xNew)) A ∧
    tensorForgetVariable xNew (tensorIntroduceVariable B) = B ∧
    tensorRepresent x (tableForgetClause T k) =
      tensorRepresent x (T (k, false)) + tensorRepresent x (T (k, true))  := by
  refine ⟨IncidenceIPS.VariableForgetBridge.tensorForgetVariable_evaluation x xNew A,
    tensor_forget_introduce xNew B, ?_⟩
  change tensorRepresent x (tensorAdd (T (k, false)) (T (k, true))) = _
  exact IncidenceTreeDP.TensorBridge.tensorRepresent_add x (T (k, false)) (T (k, true))

#print axioms solution
