-- Prove2me | solution 1 for SmaleNinth.masked_witness_program_ordered_field
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T21:43:26.418437+00:00
-- url     : https://prove2.me/submissions/1f156700-3fc8-469d-8d5e-430bbc63f3bc

-- Adapted from OpenAI's WitnessProgramBody.lean and WitnessProgram.lean (Apache-2.0).
import Definitions.hex_a6.hex_cb.Def_OAILP_Recovery_WitnessProgramCode
import Definitions.hex_9a.hex_e7.Def_OAILP_Recovery_WitnessProgramData
import Definitions.hex_d2.hex_09.Def_OAILP_RAM_RAMPolynomial
import Theorems.hex_a1.hex_e4.Thm_OAI_Optimization_LinearProgramming_Recovery_WitnessTable_program_run
import Theorems.hex_2d.hex_95.Thm_OAI_Optimization_LinearProgramming_Recovery_Publish_fromOdd_spec
import Theorems.hex_ce.hex_44.Thm_SmaleNinth_masked_input_ordered_field
import Theorems.hex_71.hex_df.Thm_SmaleNinth_witness_tableau_ordered_field
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.GCongr

open Matrix OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open OAI.Optimization.LinearProgramming.Geometry OAI.Optimization.LinearProgramming.Recovery
open Polynomial

-- These dimension bounds are the same as in the original rational proof.
private theorem preprocessingBound (h n : ℕ) :
    MaskedInput.programTime h n ≤ MaskedDecision.preparePolynomial.eval (h+n) := by
  simp only [MaskedDecision.preparePolynomial, eval_add, eval_mul, eval_X, eval_pow, eval_one, eval_ofNat]
  unfold MaskedInput.programTime MaskedInput.time MaskedInput.words uniformTableTime uniformEntryTime
  have prod : h*n ≤ (h+n)^2 := by rw [pow_two]; gcongr <;> omega
  gcongr <;> omega

private theorem solverBound (h n : ℕ) : WitnessSolve.callTime n (h+n+1) ((n+1)*(h+n+1)+2) ≤
    WitnessSolve.normalizedCallPolynomial.eval (h+n) := by
  simp only [WitnessSolve.normalizedCallPolynomial, eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]
  unfold WitnessSolve.callTime WitnessSolve.solverTime
  have area : (n+1)*(h+n+1) ≤ (h+n+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have dims : n+(h+n+1)+1 ≤ 2*(h+n)+2 := by omega
  have pow := Nat.pow_le_pow_left dims 9
  omega

private theorem bodyBound (h n : ℕ) : WitnessProgram.bodyTime h n ≤ WitnessProgram.bodyPolynomial.eval (h+n) := by
  have staged := preprocessingBound h n
  have solved := solverBound h n
  simp only [WitnessProgram.bodyPolynomial, eval_add, eval_mul, eval_X, eval_ofNat]
  unfold WitnessProgram.bodyTime WitnessSolve.time WitnessExport.time WitnessTable.capacity WitnessTable.words Publish.oddTime
  omega

private theorem bodyRun {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {h n : ℕ}
    (E : Matrix (Fin h) (Fin n) K) (S : Finset (Fin n)) (hn : 0 < n) (w : Fin n → K)
    (answer : Elimination.solve (WitnessProgram.system E S hn) (WitnessProgram.rhs h n) = some w) :
    ∃ out, WitnessProgram.body.Run (fun _ : K => True)
      (Odd.memory (start [] ([] : List K)).memory (start [h,n] (MaskedInput.bundle E S)).memory)
      (WitnessProgram.bodyTime h n) out ∧ ∀ j : Fin n, out.data j.val = w j := by
  let P := fun _ : K => True
  let blank := (start [] ([] : List K)).memory
  let dst := WitnessTable.destination h n
  let cap := WitnessTable.capacity h n
  have blankFoot : Footprint 0 (blank.atPC 0) := ⟨fun _ => le_rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨v, cv, hcv, prepared, regs, read⟩ := SmaleNinth.masked_input_ordered_field E S P
    True.intro True.intro (fun _ => True.intro)
  obtain ⟨t, ct, hct, written, raw, dstAt, lenAt⟩ := WitnessTable.program_run (maskedEquations E S) hn P
    v prepared.safe_end True.intro True.intro regs read
  have fit : 0 < cap := by unfold cap WitnessTable.capacity; omega
  have size : (n+1)*(h+n+1) ≤ cap := by unfold cap WitnessTable.capacity WitnessTable.words; omega
  have dims : 2 ≤ cap := by unfold cap WitnessTable.capacity; omega
  have dstHigh : 5 ≤ dst := by unfold dst WitnessTable.destination WitnessTable.tableBase; omega
  have dstRoom : n ≤ Odd.slot dst := by unfold dst WitnessTable.destination WitnessTable.tableBase Odd.slot; omega
  obtain ⟨native, caller, solved, coords, indices, _, _⟩ := SmaleNinth.witness_tableau_ordered_field
    (WitnessProgram.system E S hn) (WitnessProgram.rhs h n) blank t (WitnessTable.tableBase h n) 208 cap 0 dst
    raw blankFoot fit size dims dstAt lenAt dstHigh w answer
  obtain ⟨out, published, values, _, _⟩ := Publish.fromOdd_spec 0 n dst native caller w P
    (fun _ => True.intro) (fun _ => True.intro) hn dstRoom
    ((indices 210 (by decide)).trans dstAt) ((indices 211 (by decide)).trans lenAt) coords
  have begin := Odd.leaf_run P blank (fun _ => True.intro) prepared
  have tabulate := Odd.leaf_run P blank (fun _ => True.intro) written
  refine ⟨out, (begin.seq (tabulate.seq (solved.seq (Fragment.Run.ofBlock published)))).mono ?_, values⟩
  unfold WitnessProgram.bodyTime
  dsimp only [cap]
  omega

theorem solution {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {h n : ℕ} (E : Matrix (Fin h) (Fin n) K) (S : Finset (Fin n)) (hn : 0 < n) (w : Fin n → K)
    (answer : Elimination.solve (WitnessProgram.system E S hn) (WitnessProgram.rhs h n) = some w) :
    ∃ k ≤ WitnessProgram.clockPolynomial.eval (h+n), ∃ tr : Fin (k+1) → State K,
      Trace WitnessProgram.program (start [h,n] (MaskedInput.bundle E S)) k tr ∧
      (tr (Fin.last k)).output = some 0 ∧ ∀ j : Fin n, (tr (Fin.last k)).data j.val = w j := by
  obtain ⟨out, work, vector⟩ := bodyRun E S hn w answer
  have size : (MaskedInput.bundle E S).length = MaskedDecision.lengthTerm.value (Boot.dimensions h n) := by
    change (MaskedInput.bundle E S).length = h*n+n
    simp [MaskedInput.bundle, encodedGramInput]
  have count := (bodyBound h n).trans
    (polynomial_eval_le_polyBound WitnessProgram.bodyPolynomial (h+n))
  obtain ⟨k, hk, tr, trace, tag, data, _⟩ := Boot.publicDecision_correct MaskedDecision.lengthTerm
    WitnessProgram.body (.addrLT 0 0) 0 0 (WitnessProgram.bodyPolynomial.eval 1) WitnessProgram.bodyPolynomial.natDegree
    h n (MaskedInput.bundle E S) (fun _ : K => True) out size (fun _ => True.intro) True.intro (work.mono count)
  exact ⟨k, hk, tr, trace, by simpa using tag, fun j => (congrFun data j.val).trans (vector j)⟩
