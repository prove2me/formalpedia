-- Prove2me | solution 1 for IntMul.Kappa.campaign_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-11-30T18:36:40.337302+00:00
-- url     : https://prove2.me/submissions/83feb029-9042-40c2-9fbb-5934a9038a2f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_47.hex_ff.Def_IntMul_MultitapeModel
import Theorems.hex_ad.hex_75.Thm_IntMul_Kappa_kappaBound_of_polylog_slack
import Theorems.hex_69.hex_87.Thm_IntMul_Kappa_near_sqrt_log_machine

theorem solution : IntMul.KappaBound (0.4999 : ℝ) := by
  obtain ⟨M, C, A, n₀, _hC, hcorr, hT⟩ := IntMul.Kappa.near_sqrt_log_machine
  refine IntMul.Kappa.kappaBound_of_polylog_slack (0.4999 : ℝ) (9999 / 20000 : ℝ)
    C A ?_ M hcorr n₀ ?_
  · norm_num
  · intro n hn
    have hExp : (1 : ℝ) - (9999 / 20000 : ℝ) = (10001 / 20000 : ℝ) := by
      norm_num
    simpa only [hExp] using hT n hn
