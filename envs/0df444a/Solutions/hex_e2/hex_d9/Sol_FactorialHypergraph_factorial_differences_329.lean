-- Prove2me | solution 1 for FactorialHypergraph.factorial_differences_329
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:28:52.368798+00:00
-- url     : https://prove2.me/submissions/8667fc3c-b7c4-4e23-ae70-3e2cf7a4546a

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_a4.hex_f0.Def_FactorialHypergraph_Example329

set_option autoImplicit true
open FactorialHypergraph
namespace FactorialHypergraph
theorem _root_.solution :
    ∀ k, 1 ≤ k → k ≤ 5 → ¬ (329 - k.factorial).Prime ∧ 1 < 329 - k.factorial := by
  intro k hk1 hk5
  interval_cases k <;>
    refine ⟨by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
end FactorialHypergraph
