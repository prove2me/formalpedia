-- Prove2me | Theorems.hex_1e.hex_6a.Thm_Cmp6_zeroEquiv_algebraMap
-- name    : Cmp6.zeroEquiv_algebraMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:02:29.617556+00:00
-- url     : https://prove2.me/theorems/1e6a4d4a-0da1-5298-8daf-226df9a4c9bc
-- title:
--   Cmp6: zero Equiv algebra Map
-- statement:
--   The Cmp6 construction uses the zero Equiv algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/CrystallinePeriodRings/AcrisNAlgebraMapAinf.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/CrystallinePeriodRings/AcrisNAlgebraMapAinf.lean#L26-L28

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

theorem Cmp6.zeroEquiv_algebraMap (a : Reformulated.AutPerF.Ainf l (NC l)) :
    zeroEquiv l (algebraMap _ (Reformulated.AutPerF.AcrisZero l (NC l)) a) =
      algebraMap (AInf ℂ_[l] l) (ACris.ACrisZero ℂ_[l] l) a := by sorry
