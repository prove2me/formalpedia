-- Prove2me | Theorems.hex_33.hex_38.Thm_RSGPaper_QuarticCanonicalGuards_raw_equation
-- name    : RSGPaper.QuarticCanonicalGuards.raw_equation
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T17:32:48.382811+00:00
-- url     : https://prove2.me/theorems/3338a163-729a-5b2f-8bf1-0844b6e87313
-- title:
--   The canonical profile satisfies every guard row
-- statement:
--   For each clause list, channel, and copy, applying any guard row to the derivative of the canonical primary profile along its guard direction produces the row's assigned bit.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticCanonicalGuards.raw_equation :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side)) (channel : RSGPaper.QuarticGraphSteps.Channel)
  (copy : Bool) (w : RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.BooleanMonomials.Bit)
  (dir x : RSGPaper.Pos (RSGPaper.QuarticCanonicalProfiles.posWidth side)),
  ∀ r ∈ RSGPaper.QuarticGuardTable.guardRows clauses channel copy dir,
    r.1 ((RSGPaper.delta dir) (RSGPaper.QuarticCanonicalProfiles.primaryProfile w) x) = r.2 := by sorry
