-- Prove2me | Theorems.hex_38.hex_6c.Thm_Cmp6_acrisNHom_algebraMap
-- name    : Cmp6.acrisNHom_algebraMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:02:25.232122+00:00
-- url     : https://prove2.me/theorems/386cfab1-870b-5c9a-985f-c93131c59305
-- title:
--   Cmp6: acris NHom algebra Map
-- statement:
--   The Cmp6 construction uses the acris NHom algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/CrystallinePeriodRings/AcrisNAlgebraMapAinf.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/CrystallinePeriodRings/AcrisNAlgebraMapAinf.lean#L21-L24

import Mathlib
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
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

theorem Cmp6.acrisNHom_algebraMap (y : Reformulated.AutPerF.AcrisZero l (NC l)) :
    acrisNHom l (algebraMap _ (Reformulated.AutPerF.Acris l (NC l)) y) =
      algebraMap (ACris.ACrisZero ℂ_[l] l) (ACris.ACris ℂ_[l] l) (zeroEquiv l y) := by sorry
