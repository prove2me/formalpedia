-- Prove2me | Theorems.hex_34.hex_81.Thm_PvsNP_batched_prefix_handoff
-- name    : PvsNP.batched_prefix_handoff
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T04:05:06.93777+00:00
-- url     : https://prove2.me/theorems/34816f95-8501-4b49-9ca2-f276213f451f
-- title:
--   Batched prefix witnesses remain valid across an arbitrary partition
-- statement:
--   Each code describes a word. A live packet contains a code whose word extends the prefix seen so far. A dead packet means no code extends that prefix. Suppose the local update uses only the current cutoff, the current live code, and the next block to find a code extending the recovered prefix followed by the new block, or correctly reports there is none. After processing any list of blocks, the final cutoff equals the length of the full processed prefix and the packet has the same correctness invariant.
-- source:
--   Compatible bounded-size circuit witnesses at many stored-tape MCSP cuts.

import Mathlib.Data.List.Infix

set_option autoImplicit false

theorem PvsNP.batched_prefix_handoff {Code Symbol : Type}
    (word : Code → List Symbol)
    (choose : ℕ → Code → List Symbol → Option Code)
    (valid : ∀ cut old block,
      match choose cut old block with
      | none => ¬ ∃ c, (word old).take cut ++ block <+: word c
      | some c => (word old).take cut ++ block <+: word c)
    (seen : List Symbol) (packet : Option Code)
    (initial : match packet with
      | none => ¬ ∃ c, seen <+: word c
      | some c => seen <+: word c)
    (blocks : List (List Symbol)) :
    let terminal := blocks.foldl
      (fun (state : ℕ × Option Code) block =>
        (state.1 + block.length, state.2.bind (fun old => choose state.1 old block)))
      (seen.length, packet)
    terminal.1 = (seen ++ blocks.flatten).length ∧
      match terminal.2 with
      | none => ¬ ∃ c, seen ++ blocks.flatten <+: word c
      | some c => seen ++ blocks.flatten <+: word c := by sorry
