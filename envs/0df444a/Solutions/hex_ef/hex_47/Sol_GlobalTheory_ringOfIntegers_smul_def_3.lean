-- Prove2me | solution 3 for GlobalTheory.ringOfIntegers_smul_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:52:17.326585+00:00
-- url     : https://prove2.me/submissions/30ea6447-5ebe-40a3-9b30-6a39f662b87b

import Mathlib
import Definitions.hex_c2.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemUnitaryGroupIffIsIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField
open GlobalTheory
universe u v
attribute [instance] HermModule.addCommGroup HermModule.module
attribute [instance] HermSpace.addCommGroup HermSpace.module HermSpace.finite
attribute [simp] IsStarFixed.star_algebraMap
variable (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V]
variable {K V}
theorem solution (a : 𝓞 K) (x : V) : a • x = (a : K) • x := by 
  rfl
