-- Prove2me | solution 1 for HKOT23.FiniteDecoder.reversible_with_distinct_outputs
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-08T18:59:42.499038+00:00
-- url     : https://prove2.me/submissions/a4dfc909-a648-4508-8dba-ee71cdbf15f6

import Theorems.hex_98.hex_0c.Thm_section5_boolean_list_compile
import Theorems.hex_85.hex_82.Thm_section5_affine_copy_circuit

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership Thm410Router

private theorem values_length (l : List BoolGate) (v : List Bool) :
    (section5_boolean_values l v).length = v.length + l.length := by
  induction l generalizing v with
  | nil => simp [section5_boolean_values]
  | cons g l ih =>
    change (section5_boolean_values l (v ++ [g.value v])).length = v.length + (g :: l).length
    simp [ih]
    omega

private theorem sequential_action {m : ℕ} (a c : Circuit gatesRev m)
    (v : EuclideanSpace ℂ (Qubits m)) :
    act (Circuit.unitary (a ++ c)) v = act c.unitary (act a.unitary v) := by
  simp only [Circuit.unitary, List.map_append, List.reverse_append, List.prod_append]
  simp [act, Matrix.mulVec_mulVec]

theorem solution {n r : ℕ} (C : BoolCircuit n r) (hC : C.WellFormed) :
    ∃ (c : Circuit gatesRev (n+(C.size+r))) (out : Fin r ↪ Fin (n+(C.size+r))),
      c.size ≤ 3*C.size+2*r ∧
      ∀ x : Qubits n, ∃ z : Qubits (n+(C.size+r)),
        act c.unitary (ket (Fin.append x (fun _ : Fin (C.size+r) => false))) = ket z ∧
        ∀ j, z (out j) = C.eval x j := by
  let m := n+(C.size+r)
  let src (i : Fin r) : Fin m := ⟨C.outputs i, Nat.lt_of_lt_of_le (hC.2 i) (by simp [m,BoolCircuit.size])⟩
  let dst : Fin r ↪ Fin m :=
    ⟨fun i => ⟨n+C.size+i, by dsimp [m]; omega⟩,
      by intro i j h; apply Fin.ext; have H := congrArg Fin.val h; dsimp at H; omega⟩
  have hdisj : ∀ i j, src i ≠ dst j := by
    intro i j h
    have H := congrArg Fin.val h
    change C.outputs i = n+C.size+j at H
    have hout : C.outputs i < n+C.size := hC.2 i
    omega
  obtain ⟨a, ha, haAct⟩ := section5_boolean_list_compile C.gates m n
    (by change n+C.size ≤ m; dsimp [m]; omega)
    (fun k hk => hC.1 ⟨k,hk⟩)
  obtain ⟨c, hc, hcAct⟩ := section5_affine_copy_circuit src dst (fun _ => false) hdisj
  refine ⟨a ++ c,dst, ?_, ?_⟩
  · simp only [Circuit.size, List.length_append]
    exact Nat.add_le_add ha hc
  intro x
  let y := section5_boolean_memory m (section5_boolean_values C.gates (List.ofFn x))
  have hinit : Fin.append x (fun _ : Fin (C.size+r) => false) =
      section5_boolean_memory m (List.ofFn x) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [section5_boolean_memory, List.getD_eq_getElem?_getD]
    · have h : (List.ofFn x).length ≤ (Fin.natAdd n i).val := by simp
      simp [section5_boolean_memory,List.getD_eq_default _ _ h]
  have hblank : ∀ i, y (dst i) = false := by
    intro i
    change (section5_boolean_values C.gates (List.ofFn x)).getD (n+C.size+i) false = false
    apply List.getD_eq_default
    simp [values_length,BoolCircuit.size]
  refine ⟨updateOn dst y (section5_affine_bit src (fun _ => false) y), ?_, ?_⟩
  · rw [sequential_action,hinit,haAct _ (List.length_ofFn),hcAct _ hblank]
  · intro j
    rw [updateOn_apply_emb]
    rfl
