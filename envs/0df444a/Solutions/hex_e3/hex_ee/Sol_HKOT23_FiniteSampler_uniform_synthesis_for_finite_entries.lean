-- Prove2me | solution 1 for HKOT23.FiniteSampler.uniform_synthesis_for_finite_entries
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:42:12.781954+00:00
-- url     : https://prove2.me/submissions/0d3fe65c-cabc-4115-9de0-b8bb6b4c1855

import Mathlib
import Theorems.hex_5d.hex_3f.Thm_compiler_exact_circuit_synthesis

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership Matrix

theorem solution (n : ℕ) (hn : 1 ≤ n) (F : Finset ℂ) :
    ∃ K : ℕ, ∀ U : Matrix.unitaryGroup (Qubits n) ℂ,
      (∀ i j, U.val i j ∈ F) →
      ∃ C : Circuit gates12 n, C.unitary = U.val ∧ C.size ≤ K := by
  classical
  let I := Qubits n → Qubits n → F
  let mat (i : I) : Matrix (Qubits n) (Qubits n) ℂ := Matrix.of (fun x y => (i x y : ℂ))
  let J := {i : I // mat i ∈ Matrix.unitaryGroup (Qubits n) ℂ}
  let cert (i : J) := compiler_exact_circuit_synthesis n hn (mat i.val) i.property
  let c (i : J) := (cert i).choose
  let K := (Finset.univ : Finset J).sup (fun i => (c i).size)
  refine ⟨K,?_⟩
  intro U hU
  let i : I := fun x y => ⟨U.val x y,hU x y⟩
  have E : mat i = U.val := rfl
  let j : J := ⟨i,E.symm ▸ U.property⟩
  refine ⟨c j,(cert j).choose_spec.trans E,?_⟩
  exact Finset.le_sup (f := fun i : J => (c i).size) (Finset.mem_univ j)
