-- Prove2me | solution 2 for OpenSearchLivenessTimed.delta_star_sufficient
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:12:22.450485+00:00
-- url     : https://prove2.me/submissions/e6a43b36-5158-44fe-836e-e206f8f0fae9

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
theorem solution (t0 D P δ win competitor : Int)
    (hwin : win ≤ t0 + 4 * D + P) (hcomp : t0 + δ ≤ competitor)
    (hδ : 4 * D + P < δ) : win < competitor := by
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; try omega; try linarith; try positivity; try gcongr)
  | grind
  | aesop
