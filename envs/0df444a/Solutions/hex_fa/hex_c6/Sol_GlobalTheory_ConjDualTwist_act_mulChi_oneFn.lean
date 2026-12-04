-- Prove2me | solution 1 for GlobalTheory.ConjDualTwist.act_mulChi_oneFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:12:45.563582+00:00
-- url     : https://prove2.me/submissions/d645a85c-a4a7-40db-9407-d10fec48f79c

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
namespace GlobalTheory.ConjDualTwist
theorem _root_.solution (ψ : HChar E) (o : Op E m) :
    act o (mulChi m ψ (oneFn E m)) = (((opMul ψ o : ℂˣ) : ℂ) * opTriv o + opAdd ψ o) • mulChi m ψ (oneFn E m) := by
  rw [act_mulChi, act_oneFn, smul_smul, ← add_smul, map_smul]
end GlobalTheory.ConjDualTwist
