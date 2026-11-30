-- Prove2me | Theorems.hex_37.hex_cb.Thm_Formalism_L2_Th1_E_gauss_multiplicative
-- name    : Formalism.L2.Th1.E.gauss_multiplicative
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T08:51:58.588291+00:00
-- url     : https://prove2.me/theorems/37cba29c-0831-40fa-b8b5-e82da335690d
-- title:
--   E: gauss multiplicative
-- statement:
--   The E construction uses the gauss multiplicative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/Series.lean#L267-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/Series.lean#L267-L269

import Definitions.hex_37.hex_9f.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementU
import Definitions.hex_51.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_Series
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E

theorem Formalism.L2.Th1.E.gauss_multiplicative : GaussMul := by sorry
