-- Prove2me | Theorems.hex_18.hex_1f.Thm_PI_OrbJet_OJ_rename_minorXZ
-- name    : PI.OrbJet.OJ.rename_minorXZ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:47:46.282793+00:00
-- url     : https://prove2.me/theorems/181fe46b-9074-5f81-84c4-28ec4f26edf6
-- title:
--   OJ: rename minor XZ
-- statement:
--   The OJ construction uses the rename minor XZ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetRen.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetRen.lean#L24-L34

import Definitions.hex_f7.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetMul
import Definitions.hex_05.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetRen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.OrbJet PI.OrbJet.OJ
variable {Lt Lt' : Type} {N0 N1 : ℕ}

theorem PI.OrbJet.OJ.rename_minorXZ (φ : Lt ↪ Lt') (s : Lt) (p : ℕ) (I : Fin p ↪o Fin N1) :
    MvPolynomial.rename (xzMap (N0 := N0) (N1 := N1) φ) (minorXZ N0 N1 s p I) = minorXZ N0 N1 (φ s) p I := by sorry
