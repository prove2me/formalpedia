-- Prove2me | Theorems.hex_23.hex_f4.Thm_FirstPassageLinearTransport_TimeoutRecertificationRun_toCertifiedRankChain
-- name    : FirstPassageLinearTransport.TimeoutRecertificationRun.toCertifiedRankChain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T12:42:31.54355+00:00
-- url     : https://prove2.me/theorems/23f48d49-480c-5b50-9d6b-320b6ac759f4
-- title:
--   Timeout Recertification Run: to Certified Rank Chain
-- statement:
--   Every timeout run is a rank-scaled chain for any fixed positive rational
--   contraction dominated by both the high and moving-low ratios.
--
--   Source: https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/TimeoutRun.lean#L342-L371
-- source:
--   https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/TimeoutRun.lean#L342-L371

import Definitions.hex_05.hex_ce.Def_FirstPassageLinearTransport_TimeoutDensity
import Definitions.hex_24.hex_54.Def_FirstPassageLinearTransport_ShrinkingBarrierRun
import Definitions.hex_08.hex_bb.Def_FirstPassageLinearTransport_RankScaledLoss
import Definitions.hex_43.hex_a3.Def_FirstPassageLinearTransport_TimeoutRun
import Theorems.hex_5a.hex_f3.Thm_FirstPassageLinearTransport_MixedRecertificationRun_toCertifiedRankChain
import Theorems.hex_80.hex_0f.Thm_FirstPassageLinearTransport_RecertificationRun_toCertifiedRankChain

set_option autoImplicit true
open FirstPassageLinearTransport
noncomputable section

theorem FirstPassageLinearTransport.TimeoutRecertificationRun.toCertifiedRankChain
    {P : TimeoutHighRunData} {K₀ : ℝ} {rStar : ℚ}
    {L M S n elapsed q : ℕ}
    (hrStar : 0 < rStar) (hStarHi : rStar ≤ P.rHi)
    (hStarLo : (rStar : ℝ) ≤ movingLowRatio K₀ L)
    (hrun : TimeoutRecertificationRun P K₀ L M S n elapsed q) :
    CertifiedRankChain rStar n elapsed q := by sorry
