-- Prove2me | solution 1 for FactorialHypergraph.sieveProduct_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:20:10.805159+00:00
-- url     : https://prove2.me/submissions/ed66a8d0-43c7-4aad-8c79-6417c1abba46

import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Theorems.hex_1a.hex_46.Thm_FactorialHypergraph_sieveProduct_factor_mem

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {m : ℕ} {z : ℝ} : 0 < sieveProduct m z :=
  Finset.prod_pos (fun _l hl => (sieveProduct_factor_mem hl).1)
end FactorialHypergraph
