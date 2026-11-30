-- Prove2me | Theorems.hex_04.hex_bf.Thm_Formalism_L2_Th1_E_nonsingular_norm
-- name    : Formalism.L2.Th1.E.nonsingular_norm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:02:26.556206+00:00
-- url     : https://prove2.me/theorems/04bfe742-5646-490d-a5c2-329153c85b42
-- title:
--   E: nonsingular norm
-- statement:
--   The E construction uses the nonsingular norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/NonsingularNorm.lean#L132-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/NonsingularNorm.lean#L132-L148

import Definitions.hex_37.hex_9f.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementU
import Definitions.hex_4e.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_NonsingularNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open unitAtAlt WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

theorem Formalism.L2.Th1.E.nonsingular_norm : NonsingNorm := by sorry
