-- Prove2me | solution 1 for FactorialHypergraph.exists_cover_of_coveringSystem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:55:16.07659+00:00
-- url     : https://prove2.me/submissions/77c58306-89ee-4334-a787-9921d5eeded3

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Theorems.hex_5f.hex_a1.Thm_FactorialHypergraph_RainbowCover_log_modulus_eq_weight
import Theorems.hex_7f.hex_c0.Thm_FactorialHypergraph_mem_fiber


set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {L : ℕ}
namespace FactorialHypergraph
theorem _root_.solution (S : CoveringSystem L) :
    ∃ C : RainbowCover L, C.Q = S.Q ∧ C.modulus = S.modulus ∧
      C.weight = Real.log (S.modulus : ℝ) := by
  refine ⟨{ Q := S.Q, res := fun _ => S.A
            prime_mem := S.prime_mem
            lt_mem := S.lt_mem
            mem_lt_factorial := S.mem_lt_factorial
            fiber_nonempty := ?_
            covers := ?_ }, rfl, rfl, ?_⟩
  · intro q hq
    obtain ⟨k, hkV, hk⟩ := S.hits q hq
    exact ⟨k, mem_fiber.mpr ⟨hkV, hk.symm⟩⟩
  · intro k hk
    obtain ⟨q, hq, hkq⟩ := S.covered k hk
    exact ⟨q, hq, mem_fiber.mpr ⟨hk, hkq.symm⟩⟩
  · exact (RainbowCover.log_modulus_eq_weight _).symm
end FactorialHypergraph
