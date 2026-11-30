-- Prove2me | solution 1 for FactorialHypergraph.hFactor_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:21:54.915196+00:00
-- url     : https://prove2.me/submissions/2617c8f5-bba3-46df-93c9-24ebdbc38325

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Theorems.hex_96.hex_89.Thm_FactorialHypergraph_one_le_hFactor

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {m : ℕ} : 0 ≤ hFactor m := le_trans zero_le_one one_le_hFactor
end FactorialHypergraph
