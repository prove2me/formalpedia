-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.reversible_component_select_copy
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T22:36:34.910552+00:00
-- url     : https://prove2.me/submissions/897757e3-b4ef-43ac-b30e-c2c73c1e298f

import Mathlib
import Definitions.hex_26.hex_4c.Def_Section5Verified_Section5ReversibleBooleanCompiler
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Theorems.hex_fe.hex_f9.Thm_section5_boolean_program_action
open QAlgorithms QuantumLTF.Membership Thm49Primitives
set_option autoImplicit false
theorem solution
    {m a : ℕ} (f : Fin m) (x y : Fin a → Fin m) (out : Fin a ↪ Fin m)
    (hf : ∀ i, f ≠ out i) (hx : ∀ i j, x i ≠ out j) (hy : ∀ i j, y i ≠ out j) :
    ∃ C : Circuit gatesRev m, C.size ≤ 3*a ∧
      ∀ z : Qubits m, ∃ z' : Qubits m, act C.unitary (ket z) = ket z' ∧
        (∀ j, j ∉ Set.range out → z' j = z j) ∧
        ∀ i, z' (out i) = xor (z (out i)) (if z f then z (y i) else z (x i)) := by
  classical
  let gate (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t) : Section5BooleanInstruction m :=
    ⟨.and,a,b,t,ha,hb⟩
  let l (i : Fin a) : List (Section5BooleanInstruction m) :=
    [gate (x i) (x i) (out i) (hx i i) (hx i i),
     gate f (x i) (out i) (hf i) (hx i i),
     gate f (y i) (out i) (hf i) (hy i i)]
  let B (i : Fin a) := section5_compile_boolean_program (l i)
  have hgate (u v t : Fin m) (hu : u ≠ t) (hv : v ≠ t) :
      ((gate u v t hu hv).compile).length = 1 := by
    by_cases h : u = v <;> simp [gate,Section5BooleanInstruction.compile,section5_boolean_gate_circuit,h]
  have hB (i : Fin a) : (B i).size = 3 := by
    simp [B,l,section5_compile_boolean_program,Circuit.size,hgate]
  have hbit (i : Fin a) (z : Qubits m) :
      act (B i).unitary (ket z) =
        ket (Function.update z (out i) (xor (z (out i)) (if z f then z (y i) else z (x i)))) := by
    rw [show B i = section5_compile_boolean_program (l i) from rfl,section5_boolean_program_action]
    congr 1
    funext j
    by_cases hj : j = out i
    · subst j
      simp only [l,section5_eval_boolean_program,List.foldl_cons,List.foldl_nil,gate,
        Section5BooleanInstruction.eval,section5_bool_value,Function.update_self,
        Function.update_of_ne (hf i),Function.update_of_ne (hx i i),Function.update_of_ne (hy i i)]
      cases z f <;> cases z (y i) <;> cases z (x i) <;> cases z (out i) <;> rfl
    · simp [l,section5_eval_boolean_program,gate,Section5BooleanInstruction.eval,hj]
  have hrun (s : Finset (Fin a)) :
      ∃ C : Circuit gatesRev m, C.size ≤ 3*s.card ∧
        ∀ z : Qubits m, ∃ z' : Qubits m, act C.unitary (ket z) = ket z' ∧
          (∀ j, (∀ i ∈ s, j ≠ out i) → z' j = z j) ∧
          ∀ i ∈ s, z' (out i) = xor (z (out i)) (if z f then z (y i) else z (x i)) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨[],by simp [Circuit.size],fun z => ⟨z,?_,fun _ _ => rfl,?_⟩⟩
      · simp [Circuit.unitary,act]
      · simp
    | @insert i s hi ih =>
      obtain ⟨C,hC,hact⟩ := ih
      refine ⟨C ++ B i,?_,?_⟩
      · have hsize : Circuit.size (C ++ B i) = C.size + (B i).size := by simp [Circuit.size]
        rw [hsize,hB,Finset.card_insert_of_notMem hi,Nat.mul_add,Nat.mul_one]
        exact Nat.add_le_add_right hC 3
      · intro z
        obtain ⟨z',hz',hkeep,hval⟩ := hact z
        let z'' := Function.update z' (out i) (xor (z' (out i)) (if z' f then z' (y i) else z' (x i)))
        refine ⟨z'',?_,?_,?_⟩
        · rw [circuit_unitary_append,act_mul,hz',hbit]
        · intro j hj
          rw [show z'' j = z' j from Function.update_of_ne (hj i (by simp)) _ _]
          exact hkeep j (fun k hk => hj k (Finset.mem_insert_of_mem hk))
        · intro k hk
          rcases Finset.mem_insert.mp hk with h | h
          · subst k
            have ho : z' (out i) = z (out i) := by
              apply hkeep
              intro j hj he
              exact hi ((out.injective he).symm ▸ hj)
            have hf' := hkeep f (fun j _ => hf j)
            have hx' := hkeep (x i) (fun j _ => hx i j)
            have hy' := hkeep (y i) (fun j _ => hy i j)
            simp only [z'',Function.update_self,ho,hf',hx',hy']
          · have hn : out k ≠ out i := fun h' => hi ((out.injective h') ▸ h)
            rw [show z'' (out k) = z' (out k) from Function.update_of_ne hn _ _]
            exact hval k h
  obtain ⟨C,hC,hact⟩ := hrun Finset.univ
  refine ⟨C,by simpa using hC,?_⟩
  intro z
  obtain ⟨z',hz',hkeep,hval⟩ := hact z
  exact ⟨z',hz',fun j hj => hkeep j (fun k _ h => hj ⟨k,h.symm⟩),
    fun i => hval i (Finset.mem_univ _)⟩
