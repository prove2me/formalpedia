-- Prove2me | solution 2 for GlobalTheory.ConjDualTwist.pull_oneFn
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:23:01.069473+00:00
-- url     : https://prove2.me/submissions/54af263e-ac9e-4802-967b-00b10ad48fc9

import Mathlib
import Definitions.hex_05.hex_b3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousAdeleNorm_803c53859f43b0b6
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_54.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjugateDualTwistByTwistOfConjSelfDual
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory.CuspRep Formalism.L2.Host
open GlobalTheory GlobalTheory.ConjDualTwist
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {m : ℕ}
theorem solution : GlobalTheory.ThetaPull.pull E m (oneFn E m) = oneFn E m := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
