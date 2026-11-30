-- Prove2me | Theorems.hex_40.hex_17.Thm_RSGPaper_QuarticCanonicalWitness_canonical_kernel
-- name    : RSGPaper.QuarticCanonicalWitness.canonical_kernel
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T11:16:46.414128+00:00
-- url     : https://prove2.me/theorems/4017533e-0344-58f2-b4f6-06010898d97f
-- title:
--   Canonical system profiles satisfy the quartic guards
-- statement:
--   For any binary assignment on the two channels and any list of quartic clause constraints, the associated canonical system profile belongs to the guard kernel.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Theorem 5.2 and Appendix A.5, https://hexagonmath.org/2611.01261v2

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface

set_option autoImplicit false

theorem RSGPaper.QuarticCanonicalWitness.canonical_kernel :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side))
  (w : RSGPaper.QuarticGraphSteps.Channel → RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.QuarticGraphSteps.Bit),
  RSGPaper.QuarticCanonicalProfiles.systemProfile w ∈
    RSGPaper.QuarticProfileKernel.kernel (RSGPaper.QuarticGuardTable.rules clauses) := by sorry
