-- Prove2me | solution 4 for GlobalTheory.ringOfIntegers_smul_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:54:23.121808+00:00
-- url     : https://prove2.me/submissions/c611c260-a245-46d2-97ba-16c144dcd636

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
