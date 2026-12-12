-- Prove2me | solution 1 for HKOT23.FiniteSampler.embedded_gate_ket_action
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-12T17:20:00.908318+00:00
-- url     : https://prove2.me/submissions/fce4c058-3abd-4121-934d-fbce286bd6a9

import Mathlib
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership Matrix
open Thm49Primitives Thm410Router

theorem solution {q N : ℕ} (e : Fin q ↪ Fin N)
    (U : Matrix (Qubits q) (Qubits q) ℂ) (z : Qubits N) :
    act (embedOp U e) (ket z) =
      ∑ y : Qubits q, U y (z ∘ e) • ket (updateOn e z y) := by
  classical
  have E (w : Qubits N) (y : Qubits q) :
      w = updateOn e z y ↔
        (∀ i, i ∉ Set.range e → w i = z i) ∧ w ∘ e = y := by
    constructor
    · rintro rfl
      exact ⟨fun i hi => updateOn_apply_not_mem _ _ _ hi,updateOn_comp _ _ _⟩
    · rintro ⟨he,hy⟩
      funext i
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hi
        rw [updateOn_apply_emb]
        exact congrFun hy j
      · rw [updateOn_apply_not_mem _ _ _ hi]
        exact he i hi
  apply WithLp.ofLp_injective 2
  funext w
  have hAct : act (embedOp U e) (ket z) w = embedOp U e w z := by
    simp [act,ket,PiLp.single_apply,Matrix.mulVec,dotProduct,Fintype.sum_ite_eq']
  rw [hAct]
  simp only [WithLp.ofLp_sum,WithLp.ofLp_smul,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,ket,PiLp.single_apply,embedOp,Matrix.of_apply]
  by_cases H : ∀ i, i ∉ Set.range e → w i = z i
  · rw [if_pos H]
    symm
    refine (Finset.sum_eq_single (w ∘ e) ?_ (by simp)).trans ?_
    · intro y _ hne
      rw [if_neg (fun h => hne ((E w y).mp h).2.symm),mul_zero]
    · rw [if_pos ((E w (w ∘ e)).mpr ⟨H,rfl⟩),mul_one]
  · rw [if_neg H]
    symm
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [if_neg (fun h => H ((E w y).mp h).1),mul_zero]
