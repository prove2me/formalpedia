-- Prove2me | Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
-- name    : DynApproxIdx.Main.native_command_link
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:22:49.769476+00:00
-- url     : https://prove2.me/theorems/22ef8453-4eb4-5634-986b-656065a2d5c2
-- title:
--   Link bounded imperative traces into an arbitrary native RAM and certify every prefix
-- statement:
--   Every bounded trace of a fixed command with sufficient word width executes at its actual entry in an arbitrary surrounding native program with constant overhead per source instruction. All earlier native PCs remain inside the linked fragment, no input boundary completes early, the coin cursor is preserved throughout, and every prefix adds at most one occupied word per executed instruction.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 8, concrete RAM implementation and Fact 8.3. Reuses the verified public range-tree command language and the compilation argument of compiled_fragments.

import Definitions.hex_00.hex_89.Def_DynApproxIdx_Main_CommandLink

namespace DynApproxIdx.Main
open DynApproxIdx.Main.RangeTree.RAM DynBrooks

theorem native_command_link (cmd : Cmd) (room : cmd.room) (σ w : ℕ)
    (wide : (8*(cmd.degree+1))*Nat.clog 2 (σ+3) ≤ w)
    (s t : NatState) (n : ℕ) (trace : BEval (cap σ) cmd s n t) (P : Program)
    (ω : ℕ → BitVec w) (pc : ℕ) (c : Config w) (entry : c.pc=pc)
    (code : At P pc (cmd.emit.code pc)) (start : Matches s (view c)) :
    ∃ k, k ≤ (cmd.emit.size+2)*n ∧ (run P ω c k).pc=pc+cmd.emit.size ∧
      Matches t (view (run P ω c k)) ∧
      (∀ j, j<k → pc ≤ (run P ω c j).pc ∧ (run P ω c j).pc < pc+cmd.emit.size ∧ ¬ IsCompleted P (run P ω c j)) ∧
      ∀ j ≤ k, (run P ω c j).coinPos=c.coinPos ∧ usedCells (run P ω c j) ≤ usedCells c+j := by sorry
end DynApproxIdx.Main
