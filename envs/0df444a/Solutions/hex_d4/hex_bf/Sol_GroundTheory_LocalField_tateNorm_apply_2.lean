-- Prove2me | solution 2 for GroundTheory.LocalField.tateNorm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:36:29.409194+00:00
-- url     : https://prove2.me/submissions/9d35bb80-f6c7-4a4c-b3cb-2fb0c61f4be1

import Mathlib
import Definitions.hex_03.hex_c1.Def_GroundTheory_LocalFields_FilteredSurj
import Definitions.hex_54.hex_47.Def_GroundTheory_LocalFields_CompleteTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open Finset Filter
variable (G M : Type*) [Group G] [Fintype G] [CommGroup M] [MulDistribMulAction G M]
theorem solution (x : M) : tateNorm G M x = ∏ g : G, g • x := by 
  rfl
