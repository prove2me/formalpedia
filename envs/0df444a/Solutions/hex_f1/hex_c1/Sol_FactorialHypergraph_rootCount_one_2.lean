-- Prove2me | solution 2 for FactorialHypergraph.rootCount_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:02:59.540873+00:00
-- url     : https://prove2.me/submissions/2056988c-2c8c-4141-b803-7cb8f80b2af1

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
set_option autoImplicit true
open FactorialHypergraph
open Finset
theorem solution : rootCount 1 = 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
