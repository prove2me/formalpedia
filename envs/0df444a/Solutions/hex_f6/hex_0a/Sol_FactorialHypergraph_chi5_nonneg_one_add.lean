-- Prove2me | solution 1 for FactorialHypergraph.chi5_nonneg_one_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:33:13.936697+00:00
-- url     : https://prove2.me/submissions/db849bfb-e69d-4ff0-8561-7a2a26204b75

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (n : ℕ) : 0 ≤ 1 + chi5 n := by
  simp only [chi5]
  split_ifs <;> norm_num
end FactorialHypergraph
