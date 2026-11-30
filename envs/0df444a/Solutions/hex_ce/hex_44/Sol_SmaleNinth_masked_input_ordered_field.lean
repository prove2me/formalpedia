-- Prove2me | solution 1 for SmaleNinth.masked_input_ordered_field
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T15:30:01.395049+00:00
-- url     : https://prove2.me/submissions/5321b1ee-af46-4341-a134-3ce181e2976f

-- Adapted from OpenAI's MaskedProgram.lean (Apache-2.0).
import Definitions.hex_ba.hex_1f.Def_OAILP_Recovery_MaskedProgramCode
import Definitions.hex_c2.hex_3b.Def_OAILP_Recovery_MaskedLayout
import Theorems.hex_c3.hex_d6.Thm_OAI_Optimization_LinearProgramming_Recovery_MaskedInput_snapshot_run
import Theorems.hex_a0.hex_af.Thm_OAI_Optimization_LinearProgramming_Recovery_MaskedTable_program_spec
import Lean.Elab.Tactic.Omega

open Matrix OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.Geometry
open OAI.Optimization.LinearProgramming.Recovery

theorem solution {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {h n : ℕ}
    (E : Matrix (Fin h) (Fin n) K) (S : Finset (Fin n)) (P : K → Prop) (zero : P 0) (one : P 1)
    (input : ∀ j : ℕ, P ((MaskedInput.bundle E S)[j]?.getD 0)) :
    ∃ t k, k ≤ MaskedInput.programTime h n ∧
      Block.Eval (Memory.AllData P) MaskedInput.program (start [h,n] (MaskedInput.bundle E S)).memory k t ∧
      PairBuilder.InputRegs (MaskedInput.pairLayout h n) t ∧
      uniformRect (h+n) n (MaskedInput.base h n) t = maskedEquations E S := by
  obtain ⟨v, c, clock, prepared, header, top, flags⟩ := MaskedInput.snapshot_run E S P input
  obtain ⟨t, k, hk, cell, table, _, indices⟩ := MaskedTable.program_spec E S P zero one v
    prepared.safe_end header.zero header.rows header.cols header.diagonal header.flags flags
    (by unfold MaskedInput.base; omega)
    (by unfold MaskedInput.flagBase MaskedInput.bottom MaskedInput.base; omega) (Or.inr le_rfl) top
  refine ⟨t, c+k, Nat.add_le_add clock hk, prepared.seq cell, ?_, table⟩
  exact ⟨(indices 200 (Or.inr (by decide))).trans header.count,
    (indices 201 (Or.inr (by decide))).trans header.width,
    (indices 202 (Or.inr (by decide))).trans header.matrix,
    (indices 203 (Or.inr (by decide))).trans header.output,
    (indices 204 (Or.inr (by decide))).trans header.scratch,
    (indices 205 (Or.inr (by decide))).trans header.dirty⟩
