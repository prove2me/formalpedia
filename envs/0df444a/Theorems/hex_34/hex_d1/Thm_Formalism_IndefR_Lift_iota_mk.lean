-- Prove2me | Theorems.hex_34.hex_d1.Thm_Formalism_IndefR_Lift_iota_mk
-- name    : Formalism.IndefR.Lift.iota_mk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:28:45.106046+00:00
-- url     : https://prove2.me/theorems/34d1db0f-a716-5d17-a468-1fb733963974
-- title:
--   Lift: iota mk
-- statement:
--   The Lift construction uses the iota mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/OrthogonalComplementCharacterisation.lean#L142-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/OrthogonalComplementCharacterisation.lean#L142-L143

import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.IndefR Formalism.IndefR.Lift
variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

theorem Formalism.IndefR.Lift.iota_mk (dn : M →ₗ[ℂ] N) (V0 : Submodule ℂ M) (x : V0) :
    iota dn V0 (Submodule.Quotient.mk x) = dn x := by sorry
