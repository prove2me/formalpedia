-- Prove2me | Theorems.hex_35.hex_0f.Thm_UpperTheory_V_KT_cntconj
-- name    : UpperTheory.V.KT.cntconj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:17:55.3995+00:00
-- url     : https://prove2.me/theorems/350f0874-8538-4358-a94b-279a94817f23
-- title:
--   KT: cntconj
-- statement:
--   The KT construction uses the cntconj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Cntconj.lean#L7-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Cntconj.lean#L7-L41

import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_0a.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Cardsep
import Definitions.hex_e2.hex_1d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Cntconj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix UpperTheory.V UpperTheory.V.KT
open scoped ComplexOrder

theorem UpperTheory.V.KT.cntconj :
    ∀ (L : Type) [Field L] [NumberField L] (R : ℕ),
    {a : 𝓞 L | ∀ w, ‖embO w a‖ ≤ R}.Finite ∧
      {a : 𝓞 L | ∀ w, ‖embO w a‖ ≤ R}.ncard ≤ (2 * R + 1) ^ Module.finrank ℚ L := by sorry
