-- Prove2me | Theorems.hex_08.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_chartRing_le_dehomAt_range_796c06df8052
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_chartRing_le_dehomAt_range_796c06df8052
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:41:06.033748+00:00
-- url     : https://prove2.me/theorems/08ac9e18-afb3-5d33-addb-f123a2e2b6cd
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Cycle Split Point Secs chart Ring le dehom At range 796c06df8052: P2 M Ground Theory Heights  Heights Kleiman Cycle Split Point Secs chart Ring le dehom At
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Cycle Split Point Secs chart Ring le dehom At range 796c06df8052 construction uses the P2 M Ground Theory Heights  Heights Kleiman Cycle Split Point Secs chart Ring le dehom At range 796c06df8052 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PPointSecsLen.lean#L58-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PPointSecsLen.lean#L58-L81

import Mathlib
import Definitions.hex_ff.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PointSecsLenSt
import Definitions.hex_b6.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimRangeCompAddOneLe
import Definitions.hex_46.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPointSecsLen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.CycleSplit GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
variable {S : Type u} [CommRing S] {K : Type w} [Field K] [Algebra S K] {N : ℕ} {y : Fin (N + 1) → K}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_chartRing_le_dehomAt_range_796c06df8052 (hdim : ringKrullDim (Poly S N ⧸ primeOf (S := S) y) ≤ 1)
    {j : Fin (N + 1)} (hj : y j ≠ 0) (I : Chart y) : chartRing S y I ≤ (dehomAt S y j).range := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«CycleSplit».«PointSecs».«chartRing_le_dehomAt_range» := P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_chartRing_le_dehomAt_range_796c06df8052
