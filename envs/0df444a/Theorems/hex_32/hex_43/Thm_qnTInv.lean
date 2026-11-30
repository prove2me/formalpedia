-- Prove2me | Theorems.hex_32.hex_43.Thm_qnTInv
-- name    : qnTInv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T16:31:43.860801+00:00
-- url     : https://prove2.me/theorems/3243a94b-70c4-4e01-9c69-94377c43b52b
-- title:
--   qn TInv: qn TInv
-- statement:
--   The qn TInv construction uses the qn TInv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/QnTInv.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/QnTInv.lean#L10-L14

import Definitions.hex_48.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TorusInvariance_QnTInvOf
import Definitions.hex_a0.hex_d9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnMinorLeft
import Definitions.hex_a5.hex_83.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnEabPres
import Definitions.hex_9a.hex_81.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnEabGl
import Definitions.hex_d5.hex_8b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnCovLin
import Definitions.hex_e3.hex_1b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnCovDet
import Definitions.hex_46.hex_b7.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnCovHat
import Definitions.hex_6d.hex_ec.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CovariantHatSqOfLin
import Definitions.hex_a1.hex_fb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnTInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem qnTInv : Formalism.FourierDecayAlt.Q.TInvariant := by sorry
