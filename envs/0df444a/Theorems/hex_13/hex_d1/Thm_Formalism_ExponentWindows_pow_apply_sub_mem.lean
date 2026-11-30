-- Prove2me | Theorems.hex_13.hex_d1.Thm_Formalism_ExponentWindows_pow_apply_sub_mem
-- name    : Formalism.ExponentWindows.pow_apply_sub_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:22:12.233577+00:00
-- url     : https://prove2.me/theorems/13d1967b-564c-4c06-944f-678e6fd9d518
-- title:
--   Exponent Windows: pow apply sub mem
-- statement:
--   The Exponent Windows construction uses the pow apply sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/AevalApplySubEvalOneMem.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/AevalApplySubEvalOneMem.lean#L8-L19

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_8c.hex_b0.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_AevalApplySubEvalOneMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows

theorem Formalism.ExponentWindows.pow_apply_sub_mem {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (γ : Module.End R M) (U : Submodule R M) (hU : ∀ u ∈ U, γ u ∈ U) (w : M)
    (hw : γ w - w ∈ U) (n : ℕ) : (γ ^ n) w - w ∈ U := by sorry
