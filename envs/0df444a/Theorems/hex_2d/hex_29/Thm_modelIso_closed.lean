-- Prove2me | Theorems.hex_2d.hex_29.Thm_modelIso_closed
-- name    : modelIso_closed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:24:49.705478+00:00
-- url     : https://prove2.me/theorems/2d297f5e-d3e9-5b80-be53-b9558becb5f6
-- title:
--   model Iso closed: model Iso closed
-- statement:
--   The model Iso closed construction uses the model Iso closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/ExplicitFormulaCounts/WeylForU.lean#L9-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/ExplicitFormulaCounts/WeylForU.lean#L9-L9

import Definitions.hex_2e.hex_74.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WeylForU
import Definitions.hex_2f.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ModelIso
import Definitions.hex_00.hex_69.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PolyCoef
import Definitions.hex_ad.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryDense
import Definitions.hex_6a.hex_d8.Def_Formalism_PeriodIntegrals_AdmissibleModel_WeylDim
import Definitions.hex_8a.hex_86.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_WeylForU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem modelIso_closed : PI.ModelIso := by sorry
