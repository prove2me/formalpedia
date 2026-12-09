-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.clean_three_query_amplitudes
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T00:50:53.584835+00:00
-- url     : https://prove2.me/submissions/3aca40b2-2e38-4487-8061-f71285dcbabc

import Mathlib
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Example Thm410Router

private noncomputable def fill {n m : ℕ} (e : Fin n ↪ Fin m) (y : Qubits m) :
    Qubits n ↪ Qubits m :=
  ⟨updateOn e y,fun x z h => by
    funext j
    simpa [updateOn_apply_emb] using congrFun h (e j)⟩

private theorem fill_range {n m : ℕ} (e : Fin n ↪ Fin m) (y z : Qubits m) :
    z ∈ Set.range (fill e y) ↔ ∀ i ∉ Set.range e, y i = z i := by
  constructor
  · rintro ⟨x,rfl⟩ i hi
    exact (updateOn_apply_not_mem _ _ _ hi).symm
  · intro h
    refine ⟨z ∘ e, ?_⟩
    funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      exact updateOn_apply_emb e y (z ∘ e) j
    · exact (updateOn_apply_not_mem _ _ _ hi).trans (h i hi)

private theorem fiber {n m : ℕ} (e : Fin n ↪ Fin m) (U : Matrix (Qubits n) (Qubits n) ℂ)
    (ψ : EuclideanSpace ℂ (Qubits m)) (y : Qubits m) :
    act (embedOp U e) ψ y = ∑ x : Qubits n, U (y ∘ e) x * ψ (updateOn e y x) := by
  classical
  change (∑ z, embedOp U e y z * ψ z) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (fill e y)))]
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro x _
    have H := (fill_range e y (fill e y x)).mp (Set.mem_range_self x)
    change ∀ i ∉ Set.range e, y i = updateOn e y x i at H
    change embedOp U e y (updateOn e y x) * ψ (updateOn e y x) = _
    rw [embedOp,Matrix.of_apply,if_pos H,updateOn_comp]
  · intro z _ h
    have H : z ∉ Set.range (fill e y) := by simpa using h
    rw [embedOp,Matrix.of_apply,if_neg (mt (fill_range e y z).mpr H),zero_mul]

private theorem act_product {m : ℕ} (A B : Matrix (Qubits m) (Qubits m) ℂ)
    (v : EuclideanSpace ℂ (Qubits m)) : act (A*B) v = act A (act B v) := by
  simp [act, Matrix.mulVec_mulVec]

private theorem clean_fiber {n m : ℕ} (e : Fin n ↪ Fin m)
    (U : Matrix (Qubits n) (Qubits n) ℂ) (ψ : EuclideanSpace ℂ (Qubits m))
    (h : ∀ y, y ∘ e ≠ (fun _ => false) → ψ y = 0) (y : Qubits m) :
    act (embedOp U e) ψ y = U (y ∘ e) (fun _ => false) * ψ (updateOn e y (fun _ => false)) := by
  classical
  rw [fiber,Finset.sum_eq_single (fun _ => false)]
  · intro x _ hne
    rw [h _ (by rwa [updateOn_comp]),mul_zero]
  · simp

private theorem one_preparation {n q m : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (U : Matrix (Qubits (n*q+1)) (Qubits (n*q+1)) ℂ) (hU : IsQEX (q:=q) w U)
    (e : Fin (n*q+1) ↪ Fin m) (ψ : EuclideanSpace ℂ (Qubits m))
    (h : ∀ y, y ∘ e ≠ (fun _ => false) → ψ y = 0) (y : Qubits m) :
    act (embedOp U e) ψ y = qexKet (q:=q) w (y ∘ e) * ψ (updateOn e y (fun _ => false)) := by
  rw [clean_fiber _ _ _ h]
  have H := congrFun hU.2 (y ∘ e)
  have E : U (y ∘ e) (fun _ => false) = qexKet (q:=q) w (y ∘ e) := by
    simpa [act,Matrix.mulVec,dotProduct,zeroKet,ket,Pi.single_apply,Finset.sum_ite_eq'] using H
  rw [E]

theorem solution {n q m : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (U : Matrix (Qubits (n*q+1)) (Qubits (n*q+1)) ℂ) (hU : IsQEX (q:=q) w U)
    (e : Fin 3 → Fin (n*q+1) ↪ Fin m)
    (hdisj : ∀ j k, j ≠ k → ∀ i, e j i ∉ Set.range (e k))
    (ψ : EuclideanSpace ℂ (Qubits m))
    (hzero : ∀ y j, y ∘ e j ≠ (fun _ => false) → ψ y = 0) (y : Qubits m) :
    act (embedOp U (e 2) * embedOp U (e 1) * embedOp U (e 0)) ψ y =
      (∏ j, qexKet (q:=q) w (y ∘ e j)) *
        ψ (updateOn (e 0) (updateOn (e 1) (updateOn (e 2) y (fun _ => false)) (fun _ => false))
          (fun _ => false)) := by
  let ψ₀ := act (embedOp U (e 0)) ψ
  let ψ₁ := act (embedOp U (e 1)) ψ₀
  have update_other (j k : Fin 3) (h : j ≠ k) (t : Qubits m) :
      updateOn (e k) t (fun _ => false) ∘ e j = t ∘ e j :=
    funext (fun i => updateOn_apply_not_mem _ _ _ (hdisj j k h i))
  have ψ₀_zero (t : Qubits m) (j : Fin 3) (hj : j ≠ 0)
      (hz : t ∘ e j ≠ (fun _ => false)) : ψ₀ t = 0 := by
    change act (embedOp U (e 0)) ψ t = 0
    rw [one_preparation w U hU _ _ (fun y => hzero y 0),
      hzero _ j (by rwa [update_other j 0 hj]),mul_zero]
  have ψ₁_zero (t : Qubits m) (hz : t ∘ e 2 ≠ (fun _ => false)) : ψ₁ t = 0 := by
    change act (embedOp U (e 1)) ψ₀ t = 0
    rw [one_preparation w U hU _ _ (fun y => ψ₀_zero y 1 (by decide)),
      ψ₀_zero _ 2 (by decide) (by rwa [update_other 2 1 (by decide)]),mul_zero]
  rw [act_product _ _ ψ,act_product]
  change act (embedOp U (e 2)) ψ₁ y = _
  rw [one_preparation w U hU _ _ ψ₁_zero]
  unfold ψ₁
  rw [one_preparation w U hU _ _ (fun y => ψ₀_zero y 1 (by decide))]
  unfold ψ₀
  rw [one_preparation w U hU _ _ (fun y => hzero y 0)]
  rw [update_other 0 1 (by decide),update_other 0 2 (by decide),update_other 1 2 (by decide)]
  rw [Fin.prod_univ_three]
  ring
