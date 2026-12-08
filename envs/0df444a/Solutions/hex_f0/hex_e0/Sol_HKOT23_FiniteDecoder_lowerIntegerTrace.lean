-- Prove2me | solution 1 for HKOT23.FiniteDecoder.lowerIntegerTrace
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-08T18:56:40.924014+00:00
-- url     : https://prove2.me/submissions/85325afa-cb14-4d89-9190-010026b7c810

import Definitions.hex_6b.hex_d9.Def_Section5Verified_HermiteWordCircuit
import Theorems.hex_ea.hex_4f.Thm_QuantumLTF_Membership_Supplement_qht_arithmetic_word_add
import Theorems.hex_d2.hex_d2.Thm_QuantumLTF_Membership_Supplement_qht_arithmetic_word_div
import Theorems.hex_23.hex_e4.Thm_QuantumLTF_Membership_Supplement_qht_arithmetic_word_other

set_option autoImplicit false
set_option linter.all false

open QAlgorithms HermiteWordCircuit HermiteWordCircuit.Prefix
open QuantumLTF.Membership.Supplement Section5Verified.HermiteArithmetic

namespace HKOT23.FiniteDecoder

theorem emitWordProgram_size {n m : ℕ} (P : Prefix n) (zero one : Wire P)
    (regs : WordState P m) (code : List (WordInstruction m)) :
    (emitWordProgram P zero one regs code).1.gates.length ≤
      P.gates.length+(code.map fun i => i.op.cost).sum := by
  induction code generalizing P with
  | nil => simp [emitWordProgram]
  | cons i is ih =>
      rw [emitWordProgram]
      have h := i.op.size_bound P zero one (regs ∘ i.read)
      let S := emitWordInstruction P zero one regs i
      have h' := ih S.1 (S.2.1 zero) (S.2.1 one) S.2.2
      simp only [List.map_cons,List.sum_cons]
      apply h'.trans
      have hS : S.1.gates.length ≤ P.gates.length+i.op.cost := h
      rw [← Nat.add_assoc]
      exact Nat.add_le_add_right hS ((is.map fun i => i.op.cost).sum)

theorem emitWordInstruction_correct {n m : ℕ} (P : Prefix n) (zero one : Wire P)
    (regs : WordState P m) (i : WordInstruction m) (x : Fin n → Bool)
    (hz : P.bit x zero=false) (ho : P.bit x one=true)
    (hs : i.op.valid ((fun j => signedValue (P.bit x ∘ regs j)) ∘ i.read)) :
    let T := emitWordInstruction P zero one regs i
    (fun j => signedValue (T.1.bit x ∘ T.2.2 j)) =
      runWordInstruction (fun j => signedValue (P.bit x ∘ regs j)) i := by
  let S := i.op.extend P zero one (regs ∘ i.read)
  change (fun j => signedValue (S.1.bit x ∘ Function.update
    (fun j => S.2.1 ∘ regs j) i.write S.2.2 j)) = _
  funext j
  by_cases hj : j=i.write
  · subst j
    rw [Function.update_self]
    change signedValue (S.1.bit x ∘ S.2.2) = _
    rw [show runWordInstruction (fun j => signedValue (P.bit x ∘ regs j)) i i.write =
      i.op.value ((fun j => signedValue (P.bit x ∘ regs j)) ∘ i.read) from Function.update_self ..]
    exact i.op.correct P zero one (regs ∘ i.read) x hz ho hs
  · rw [Function.update_of_ne hj]
    change signedValue (S.1.bit x ∘ (S.2.1 ∘ regs j)) = _
    rw [show S.1.bit x ∘ (S.2.1 ∘ regs j) = P.bit x ∘ regs j from
      funext (fun k => i.op.preserve P zero one (regs j k) (regs ∘ i.read) x)]
    unfold runWordInstruction
    rw [Function.update_of_ne hj]

theorem emitWordProgram_correct {n m : ℕ} (P : Prefix n) (zero one : Wire P)
    (regs : WordState P m) (code : List (WordInstruction m)) (x : Fin n → Bool)
    (hz : P.bit x zero=false) (ho : P.bit x one=true)
    (hs : WordProgramSafe (fun j => signedValue (P.bit x ∘ regs j)) code) :
    let T := emitWordProgram P zero one regs code
    (fun j => signedValue (T.1.bit x ∘ T.2.2 j)) =
      runWordProgram (fun j => signedValue (P.bit x ∘ regs j)) code := by
  induction code generalizing P with
  | nil => rfl
  | cons i is ih =>
      rw [emitWordProgram]
      let S := emitWordInstruction P zero one regs i
      have hv : (fun j => signedValue (S.1.bit x ∘ S.2.2 j)) =
        runWordInstruction (fun j => signedValue (P.bit x ∘ regs j)) i :=
        emitWordInstruction_correct P zero one regs i x hz ho hs.1
      have hz' : S.1.bit x (S.2.1 zero) = false :=
        (i.op.preserve P zero one zero (regs ∘ i.read) x).trans hz
      have ho' : S.1.bit x (S.2.1 one) = true :=
        (i.op.preserve P zero one one (regs ∘ i.read) x).trans ho
      have hs' : WordProgramSafe (fun j => signedValue (S.1.bit x ∘ S.2.2 j)) is := by
        rw [hv]
        exact hs.2
      have H := ih S.1 (S.2.1 zero) (S.2.1 one) S.2.2 hz' ho' hs'
      dsimp only at H
      rw [hv] at H
      exact H


private theorem implementation_exists {r : ℕ} (hr : 3 ≤ r) (i : Instruction) :
    ∃ j : WordInstruction (r*2), Implements j i := by
  obtain ⟨op,dst⟩ := i
  have H := qht_arithmetic_word_other r hr
  cases op with
  | constant a => exact H.1 a dst
  | neg a => exact H.2.1 a dst
  | add a b => exact qht_arithmetic_word_add r a b dst
  | mul a b => exact H.2.2.1 a b dst
  | div a b => exact qht_arithmetic_word_div r a b dst
  | sqrt a => exact H.2.2.2.1 a dst
  | select a b c => exact H.2.2.2.2 a b c dst

noncomputable def lowerInstruction {r : ℕ} (hr : 3 ≤ r) (i : Instruction) :
    WordInstruction (r*2) :=
  Classical.choose (implementation_exists hr i)

theorem lowerStep {r : ℕ} (hr : 3 ≤ r) (u : ℕ → ℤ) (i : Instruction) :
    runWordInstruction u (lowerInstruction hr i) = i.step u :=
  (Classical.choose_spec (implementation_exists hr i)).1 u

theorem lowerValid {r : ℕ} (hr : 3 ≤ r) (u : ℕ → ℤ) (i : Instruction) :
    (lowerInstruction hr i).op.valid (u ∘ (lowerInstruction hr i).read) ↔ i.op.fits (r*2) u :=
  (Classical.choose_spec (implementation_exists hr i)).2.1 u

theorem lowerRun {r : ℕ} (hr : 3 ≤ r) (u : ℕ → ℤ) (is : List Instruction) :
    runWordProgram u (is.map (lowerInstruction hr)) = run u is := by
  induction is generalizing u with
  | nil => rfl
  | cons i is ih =>
    change runWordProgram (runWordInstruction u (lowerInstruction hr i))
      (is.map (lowerInstruction hr)) = run (i.step u) is
    rw [lowerStep,ih]

theorem lowerSafe {r : ℕ} (hr : 3 ≤ r) (u : ℕ → ℤ) (is : List Instruction) :
    WordProgramSafe u (is.map (lowerInstruction hr)) ↔ safe (r*2) u is := by
  induction is generalizing u with
  | nil => rfl
  | cons i is ih =>
    change (let j := lowerInstruction hr i
      j.op.valid (u ∘ j.read) ∧ WordProgramSafe (runWordInstruction u j) (is.map (lowerInstruction hr))) ↔
      (i.op.fits (r*2) u ∧ safe (r*2) (i.step u) is)
    dsimp only
    rw [lowerValid hr u i,lowerStep,ih]

theorem lowerCost {r : ℕ} (hr : 3 ≤ r) (i : Instruction) :
    (lowerInstruction hr i).op.cost ≤ 64*(r*2+1)^2 :=
  (Classical.choose_spec (implementation_exists hr i)).2.2

theorem lowerProgramCost {r : ℕ} (hr : 3 ≤ r) (is : List Instruction) :
    ((is.map (lowerInstruction hr)).map fun i => i.op.cost).sum ≤ 64*(r*2+1)^2*is.length := by
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    exact (Nat.add_le_add (lowerCost hr i) ih).trans_eq (Nat.add_comm ..)

theorem _root_.solution {n r : ℕ} (hr : 3 ≤ r) (P : Prefix n)
    (zero one : Wire P) (regs : WordState P (r*2)) (code : List Instruction) :
    ∃ (Q : Prefix n) (out : WordState Q (r*2)),
      Q.gates.length ≤ P.gates.length + 64*(r*2+1)^2*code.length ∧
        ∀ x : Qubits n, P.bit x zero = false → P.bit x one = true →
          let u := fun j => signedValue (P.bit x ∘ regs j)
          safe (r*2) u code →
          ∀ j, signedValue (Q.bit x ∘ out j) = run u code j := by
  let L := code.map (lowerInstruction hr)
  let T := emitWordProgram P zero one regs L
  refine ⟨T.1,T.2.2,?_,?_⟩
  · exact (emitWordProgram_size P zero one regs L).trans (Nat.add_le_add_left (lowerProgramCost hr code) _)
  · intro x hz ho u hs j
    have H := emitWordProgram_correct P zero one regs L x hz ho ((lowerSafe hr u code).2 hs)
    exact (congrFun H j).trans (congrFun (lowerRun hr u code) j)

end HKOT23.FiniteDecoder
