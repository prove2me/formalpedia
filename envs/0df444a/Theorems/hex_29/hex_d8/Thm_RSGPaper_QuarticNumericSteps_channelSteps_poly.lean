-- Prove2me | Theorems.hex_29.hex_d8.Thm_RSGPaper_QuarticNumericSteps_channelSteps_poly
-- name    : RSGPaper.QuarticNumericSteps.channelSteps_poly
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T18:02:53.427167+00:00
-- url     : https://prove2.me/theorems/29d8cfa4-d4fa-5856-b68b-1d3193910c0e
-- title:
--   Polynomial-time steps for a single channel
-- statement:
--   The numeric step computation for a single channel is polynomial in its encoded inputs.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticNumericSteps.channelSteps_poly :
OAI.MetricKMedian.Binary.Automatic.Poly fun (x : RSGPaper.QuarticNumericSteps.Plan × ℕ) =>
  RSGPaper.QuarticNumericSteps.channelSteps x.1 x.2 := by sorry
