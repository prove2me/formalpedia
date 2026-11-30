-- Prove2me | solution 1 for SmaleNinth.oai_feasibility_real
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T10:34:38.230064+00:00
-- url     : https://prove2.me/submissions/3c07a1a1-6b72-4fd0-886b-54d12cf91391
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_9b.hex_75.Def_OAILP_RAM_CallableDecision
import Theorems.hex_8f.hex_75.Thm_SmaleNinth_real_lp_witness_fragment
import Theorems.hex_9f.hex_97.Thm_SmaleNinth_dual_output_over_ordered_field
import Theorems.hex_dc.hex_90.Thm_OAI_Optimization_LinearProgramming_Recovery_Principal_Published_decoded

open Matrix OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable

private theorem addPublishingClock (C E m d : ℕ) :
    polyBound C E (m + d) + (13 * m + 24) + 2 ≤ polyBound (C + 26) (E + 1) (m + d) := by
  let N := m + d + 1
  have h₁ : 1 ≤ N := by dsimp [N]; omega
  have hp : 1 ≤ N ^ E := Nat.succ_le_iff.mpr (Nat.pow_pos (by omega))
  have hn : N ≤ N ^ (E + 1) := by
    rw [pow_succ]
    simpa using Nat.mul_le_mul_right N hp
  have he : N ^ E ≤ N ^ (E + 1) := Nat.pow_le_pow_right h₁ (Nat.le_succ E)
  change C * N ^ E + (13 * m + 24) + 2 ≤ (C + 26) * N ^ (E + 1)
  rw [Nat.add_mul, Nat.add_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ he)
    ((show 13 * m + 24 + 2 ≤ 26 * N by dsimp [N]; omega).trans (Nat.mul_le_mul_left _ hn))

theorem solution :
    ∃ (p : RAM.Program) (c e : ℕ), ∀ (m d : ℕ), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ),
      ∃ (k : ℕ) (t : Fin (k + 1) → RAM.State ℝ),
        RAM.Trace p (RAM.start [m, d] (lpInput A b)) k t ∧ k ≤ RAM.polyBound c e (m + d) ∧
        FeasibilityOutput A b (t (Fin.last k)) := by
  obtain ⟨f, C, E, recover⟩ := SmaleNinth.real_lp_witness_fragment
  let orientation := Odd.cond (.addrLT 159 156)
  let keep := Fragment.ofBlock Block.skip
  let finish := Fragment.branch orientation keep Recovery.DualOutput.program
  let solver := f.seq finish
  let guard := Recovery.Principal.outputGuard
  refine ⟨solver.decisionProgram guard 1 0, C + 26, E + 1, ?_⟩
  intro m d hm hd A b
  obtain ⟨z, run, cases⟩ := recover m d A b hm hd
  have final : ∃ out, finish.Run (fun _ : ℝ => True) z (13 * m + 24) out ∧
      Recovery.Principal.Published A b out := by
    rcases cases with ⟨orientationTrue, x, hx, data, tag, nil⟩ |
      ⟨native, caller, atW, w, packed, orientationFalse, rows, point, high, actual, cert, norm⟩
    · have unchanged : keep.Run (fun _ : ℝ => True) z 0 z :=
        Fragment.Run.ofBlock (.skip (fun _ => True.intro))
      refine ⟨z, (Fragment.Run.branchTrue orientationTrue unchanged _).mono (by omega), ?_⟩
      exact .feasible x hx data tag nil
    · subst z
      obtain ⟨out, copied, data, tag, nil⟩ := SmaleNinth.dual_output_over_ordered_field
        native caller w atW (fun _ => True) rows point high hm actual
        (fun _ => True.intro) (fun _ => True.intro)
      have htime : Recovery.Publish.oddTime m ≤ 13 * m + 14 := by
        unfold Recovery.Publish.oddTime
        omega
      refine ⟨out, (Fragment.Run.branchFalse orientationFalse keep copied).mono (by omega), ?_⟩
      exact .infeasible (Fin.tail w) cert norm data tag nil
  obtain ⟨out, endRun, published⟩ := final
  have execute : solver.Run (fun _ : ℝ => True) (start [m, d] (lpInput A b)).memory
      (polyBound C E (m + d) + (13 * m + 24)) out := run.seq endRun
  obtain ⟨k, time, trace, valid, halt, memory, _⟩ := Fragment.run_decision execute guard 1 0
  have data : (trace (Fin.last k)).data = out.data := congrArg Memory.data memory
  exact ⟨k, trace, valid, time.trans (addPublishingClock C E m d), (published.decoded data halt).2⟩
