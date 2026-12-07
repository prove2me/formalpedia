-- Prove2me | solution 2 for Formalism.NG.QuotientPowerLengths.mem_smulRange
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:46:37.033265+00:00
-- url     : https://prove2.me/submissions/a9908a75-f9e5-4adb-9ea1-5b7e88d4eb7a

import Definitions.hex_c0.hex_e3.Def_Formalism_CharacterColumnKernels_StatementN
import Definitions.hex_b2.hex_45.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LenCokerOfDetNeZero
import Definitions.hex_8d.hex_c8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthQuotSmulRangeFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module IsDiscreteValuationRing
noncomputable section
open Formalism Formalism.NG
open Formalism.NG.QuotientPowerLengths
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
theorem solution {M : Type*} [AddCommGroup M] [Module O M] (l : O) (x : M) :
    x ∈ smulRange M l ↔ ∃ y, l • y = x := by 
  exact Iff.rfl
