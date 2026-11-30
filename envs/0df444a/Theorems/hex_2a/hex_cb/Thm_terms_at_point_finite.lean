-- Prove2me | Theorems.hex_2a.hex_cb.Thm_terms_at_point_finite
-- name    : terms_at_point_finite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:17:54.453264+00:00
-- url     : https://prove2.me/theorems/2acb0756-d52a-4139-9b74-d3a84e4ea220
-- title:
--   terms at point finite: terms at point finite
-- statement:
--   The terms at point finite construction uses the terms at point finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/TermsAtPtFinite.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/TermsAtPtFinite.lean#L8-L9

import Mathlib
import Definitions.hex_42.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_TermsAtFiniteOfFrameOpShortFin
import Definitions.hex_d0.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_FrameTop
import Definitions.hex_f7.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_DShort
import Definitions.hex_15.hex_60.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TermsAtPtFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem terms_at_point_finite (D : Formalism.BasicNotions.D7) (u u' : D.what₂.Word) : Formalism.L2.SG.TermDef.TermsAtFinite D u u' := by sorry
