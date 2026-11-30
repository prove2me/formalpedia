-- Prove2me | solution 2 for FactorialHypergraph.rootCount_five
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:04:01.660226+00:00
-- url     : https://prove2.me/submissions/6042103f-ea5d-488c-a106-db0c89d39dc7

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
set_option autoImplicit true
open FactorialHypergraph
open Finset

set_option maxHeartbeats 400000 in
theorem solution : rootCount 5 = 1 := by
  first
  | rfl
  | (simp; done)
  | (simp_all; done)
  | decide
  | (ext <;> simp)
  | (norm_num; done)
  | omega
  | (aesop)
  | (simp [rootCount]; done)
  | (simp [rootCount] <;> ring)
  | (unfold rootCount <;> simp)
  | (simp only [rootCount] <;> rfl)
