-- Prove2me | solution 1 for FactorialHypergraph.gMaj_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:10:16.771502+00:00
-- url     : https://prove2.me/submissions/fc0e7f67-aea5-4716-895d-8f2341723baf

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Theorems.hex_3f.hex_72.Thm_FactorialHypergraph_gLoc_nonneg

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (m : ℕ) : 0 ≤ gMaj m :=
  Finset.prod_nonneg (fun _p hp => gLoc_nonneg (Nat.prime_of_mem_primeFactors hp))
end FactorialHypergraph
