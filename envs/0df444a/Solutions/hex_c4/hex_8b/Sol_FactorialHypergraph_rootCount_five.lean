-- Prove2me | solution 1 for FactorialHypergraph.rootCount_five
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:22:17.400889+00:00
-- url     : https://prove2.me/submissions/968ed0e3-1736-4f3f-8664-787f4326c9a5

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution : rootCount 5 = 1 := by decide
end FactorialHypergraph
