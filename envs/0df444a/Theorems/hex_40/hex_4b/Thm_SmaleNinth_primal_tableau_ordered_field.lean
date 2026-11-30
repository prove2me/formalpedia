-- Prove2me | Theorems.hex_40.hex_4b.Thm_SmaleNinth_primal_tableau_ordered_field
-- name    : SmaleNinth.primal_tableau_ordered_field
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T13:27:19.25949+00:00
-- url     : https://prove2.me/theorems/404b3fa6-033d-594b-bc1d-565697ddc783
-- title:
--   Assemble the primal LP witness tableau over ordered fields
-- statement:
--   Given the original real or ordered-field LP input and a stored normalized witness vector, the existing final primal fragment prepares the exact augmented system for the last elimination. Its dense numerical tape contains the new right-hand side b minus the witness tail followed by the transposed original matrix. It leaves the correct input and output pointers for the elimination call, in the original time bound depending only on the dimensions.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Optimization/LinearProgramming/Recovery/PrimalTable.lean

import Definitions.hex_60.hex_8a.Def_OAILP_Recovery_PrimalTableCode
import Definitions.hex_56.hex_88.Def_OAILP_Recovery_PrimalHeader
import Definitions.hex_17.hex_5f.Def_OAILP_Recovery_SlackRAM
import Definitions.hex_fb.hex_8a.Def_OAILP_RAM_CallableRawTapes
import Definitions.hex_80.hex_d2.Def_OAILP_Elimination_Augmented
import Definitions.hex_66.hex_45.Def_OAILP_Geometry_GramEncoding

open Matrix OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open OAI.Optimization.LinearProgramming.Geometry OAI.Optimization.LinearProgramming.Recovery
open OAI.Optimization.LinearProgramming.Recovery.PrimalOutput

theorem SmaleNinth.primal_tableau_ordered_field {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m d : ℕ} (A : Matrix (Fin m) (Fin d) K)
    (b : Fin m → K) (w : Fin (m+1) → K) (s : Memory K) (raw atW cap : ℕ)
    (headers : Header m d raw atW cap s) (origin : SlackRAM.InputAt s raw A b)
    (wdata : ∀ j : Fin (m+1), s.data (atW+j.val) = w j) (high : 7 ≤ raw)
    (sep : raw+(m*d+m) ≤ atW) :
    ∃ t k, k ≤ assembleTime m d ∧ Block.Eval (Memory.AllData (fun _ : K => True)) assemble s k t ∧
      RawTapes t (tableauBase atW m) 208 cap
        (encodedGramInput (Elimination.augmentedRows A (b-Fin.tail w))) [d+1,m] ∧
      t.index 210 = pointBase atW m d ∧ t.index 211 = d := by sorry
