-- Prove2me | Theorems.hex_0e.hex_f9.Thm_Cmp6_ringEquiv_algebraMap_rat
-- name    : Cmp6.ringEquiv_algebraMap_rat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:09:03.498798+00:00
-- url     : https://prove2.me/theorems/0ef9ab9c-4583-5885-ab16-52ab0d585694
-- title:
--   Cmp6: ring Equiv algebra Map rat
-- statement:
--   The Cmp6 construction uses the ring Equiv algebra Map rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/RationalRingEquivalences/IsLogCore.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/RationalRingEquivalences/IsLogCore.lean#L23-L25

import Mathlib
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_85.hex_d8.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_RationalRingEquivalences_IsLogCore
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

theorem Cmp6.ringEquiv_algebraMap_rat {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (c : A ≃+* B) (q : ℚ) : c (algebraMap ℚ A q) = algebraMap ℚ B q := by sorry
