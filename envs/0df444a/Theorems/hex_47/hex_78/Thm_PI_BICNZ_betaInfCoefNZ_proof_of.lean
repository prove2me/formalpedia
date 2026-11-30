-- Prove2me | Theorems.hex_47.hex_78.Thm_PI_BICNZ_betaInfCoefNZ_proof_of
-- name    : PI.BICNZ.betaInfCoefNZ_proof_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:42:23.364622+00:00
-- url     : https://prove2.me/theorems/4778ddcc-2f1a-56b0-9f36-bc83e2cea148
-- title:
--   BICNZ: beta Inf Coef NZ proof of
-- statement:
--   The BICNZ construction uses the beta Inf Coef NZ proof of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/BetaInfCoefNZ.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/BetaInfCoefNZ.lean#L6-L7

import Definitions.hex_45.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_Assemble
import Definitions.hex_82.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_LimRightLimit
import Definitions.hex_bd.hex_a7.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BetaInfCoefNZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.BICNZ

theorem PI.BICNZ.betaInfCoefNZ_proof_of (hS : Formalism.FourierDecayAlt.ThreeDimData.SchurH) : Formalism.MainNotions.S.Pv.BetaCut.BetaInfCoefNZ := by sorry
