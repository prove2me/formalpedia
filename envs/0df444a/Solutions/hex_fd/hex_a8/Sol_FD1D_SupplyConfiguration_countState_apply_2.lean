-- Prove2me | solution 2 for FD1D.SupplyConfiguration.countState_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:09.621312+00:00
-- url     : https://prove2.me/submissions/3f5fcc51-727a-4ab3-a3ed-7c7d161a5b9b

import Mathlib
import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Set MeasureTheory
open FD1D.SupplyConfiguration
variable {L m : ℕ}
theorem solution (C : SupplyConfiguration L m) (i : DyadicNode L) :
    C.countState.1 i = C.leafCount i := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold C.countState; try unfold C.leafCount; first | rfl | simp_all | ring | omega | grind | aesop)
