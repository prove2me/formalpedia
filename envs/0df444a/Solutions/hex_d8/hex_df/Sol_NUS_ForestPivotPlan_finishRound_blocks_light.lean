-- Prove2me | solution 1 for NUS.ForestPivotPlan.finishRound_blocks_light
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:38:10.677771+00:00
-- url     : https://prove2.me/submissions/2db200d0-7a01-4091-aa75-42f0ac0fe0f5

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_5a.hex_07.Thm_NUS_LiveBlocks_promote_heavy_is_light

set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.ForestPivotPlan
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {st : CompressionState S P C V} {R : ℤ}
namespace NUS.ForestPivotPlan
theorem _root_.solution (plan : ForestPivotPlan st R) (L : ℕ)
    (v : {v : plan.Roots // v ∉ plan.contract.blocks.heavy L}) :
    ((plan.finishRound L).blocks.block v).card < L := by
  exact plan.contract.blocks.promote_heavy_is_light L v
end NUS.ForestPivotPlan
