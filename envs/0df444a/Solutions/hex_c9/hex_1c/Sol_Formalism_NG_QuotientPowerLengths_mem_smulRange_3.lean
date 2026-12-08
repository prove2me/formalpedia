-- Prove2me | solution 3 for Formalism.NG.QuotientPowerLengths.mem_smulRange
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:16:45.112758+00:00
-- url     : https://prove2.me/submissions/8851f3fd-c108-4364-9f41-a45cac581b17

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
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
  | (try unfold smulRange; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
