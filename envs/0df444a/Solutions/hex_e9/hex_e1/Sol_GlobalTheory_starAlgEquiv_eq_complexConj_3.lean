-- Prove2me | solution 3 for GlobalTheory.starAlgEquiv_eq_complexConj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:34:33.350487+00:00
-- url     : https://prove2.me/submissions/43484b6e-8fee-4239-8b14-0503085f43e5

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
variable (E : Type*) [Field E] [NumberField E] [IsCMField E]
theorem solution :
    starAlgEquiv (maximalRealSubfield E) E = IsCMField.complexConj E := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
