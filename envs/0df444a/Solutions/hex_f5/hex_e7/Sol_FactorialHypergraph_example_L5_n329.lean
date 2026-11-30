-- Prove2me | solution 1 for FactorialHypergraph.example_L5_n329
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:38:01.194451+00:00
-- url     : https://prove2.me/submissions/c9eb8e4b-0451-4377-a17b-152d66d9b7a7

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_a4.hex_f0.Def_FactorialHypergraph_Example329
import Theorems.hex_67.hex_d1.Thm_FactorialHypergraph_isRough_five_329
import Theorems.hex_e2.hex_d9.Thm_FactorialHypergraph_factorial_differences_329

set_option autoImplicit true
open FactorialHypergraph
namespace FactorialHypergraph
theorem _root_.solution :
    Nat.factorial 5 < 329 ∧ 329 ≤ Nat.factorial 6 ∧ IsRough 5 329 ∧
      ∀ k, 1 ≤ k → k ≤ 5 → ¬ (329 - k.factorial).Prime ∧ 1 < 329 - k.factorial :=
  ⟨by decide, by decide, isRough_five_329, factorial_differences_329⟩
end FactorialHypergraph
