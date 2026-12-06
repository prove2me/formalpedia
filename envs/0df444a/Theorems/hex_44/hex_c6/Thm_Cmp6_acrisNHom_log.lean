-- Prove2me | Theorems.hex_44.hex_c6.Thm_Cmp6_acrisNHom_log
-- name    : Cmp6.acrisNHom_log
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:08:51.200507+00:00
-- url     : https://prove2.me/theorems/44c6c7d8-9e45-5f7b-8761-5793942bad53
-- title:
--   Cmp6: acris NHom log
-- statement:
--   The Cmp6 construction uses the acris NHom log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/TeichmullerLogarithm/ZeroEquivLogTerm.lean#L38-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/TeichmullerLogarithm/ZeroEquivLogTerm.lean#L38-L57

import Mathlib
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_15.hex_a2.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_EqZeroOfPMulEqZero
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_7d.hex_b4.Def_GroundTheory_PAdicHodge_ACrisLog
import Definitions.hex_4b.hex_1a.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_TeichmullerLogarithm_ZeroEquivLogTerm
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
open _root_.WittVector
open Cmp6
variable (l : ℕ) [Fact l.Prime]
set_option maxHeartbeats 1000000

theorem Cmp6.acrisNHom_log (u : Reformulated.AutPerF.Ainf l (NC l))
    (hu : Reformulated.AutPerF.Ainf.theta l (NC l) u = 1)
    (hx : u - 1 ∈ RingHom.ker (fontaineTheta (normInteger ℂ_[l]) l)) :
    acrisNHom l (Reformulated.AutPerF.Acris.log u hu) = ACris.log hx := by sorry
