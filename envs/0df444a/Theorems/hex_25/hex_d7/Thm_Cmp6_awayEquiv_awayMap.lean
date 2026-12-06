-- Prove2me | Theorems.hex_25.hex_d7.Thm_Cmp6_awayEquiv_awayMap
-- name    : Cmp6.awayEquiv_awayMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:08:36.955063+00:00
-- url     : https://prove2.me/theorems/25d74006-5d00-51e2-8c2f-c7e8f7d3d757
-- title:
--   Cmp6: away Equiv away Map
-- statement:
--   The Cmp6 construction uses the away Equiv away Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/PadicPeriodAlgebraMaps/CPAlgebraMapPadic.lean#L28-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/PadicPeriodAlgebraMaps/CPAlgebraMapPadic.lean#L28-L41

import Mathlib
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_e1.hex_18.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_PadicPeriodAlgebraMaps_CPAlgebraMapPadic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open Cmp6
variable (l : ℕ) [Fact l.Prime]

theorem Cmp6.awayEquiv_awayMap (z : Localization.Away ((l : ℕ) : OC l)) :
    IsPerfectoidField.awayEquiv (K := ℂ_[l]) l (Reformulated.AutPerF.awayMap l (e l).toRingHom z) =
      Reformulated.AutPerF.IsUnitBall.awayEquiv (PadicComplexInt l) l z := by sorry
