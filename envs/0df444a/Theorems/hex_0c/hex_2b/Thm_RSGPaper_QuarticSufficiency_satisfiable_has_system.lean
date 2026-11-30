-- Prove2me | Theorems.hex_0c.hex_2b.Thm_RSGPaper_QuarticSufficiency_satisfiable_has_system
-- name    : RSGPaper.QuarticSufficiency.satisfiable_has_system
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T11:16:47.250998+00:00
-- url     : https://prove2.me/theorems/0c2bff74-d41c-57ae-988b-587e70cec1f7
-- title:
--   A satisfying assignment yields a colored Riemannian system
-- statement:
--   An assignment satisfying the two-channel quartic clause constraints yields a full Riemannian system on the canonical colored graph, with every witness preserving the colors.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Theorem 5.2 and Appendix A.5, https://hexagonmath.org/2611.01261v2

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface

set_option autoImplicit false

theorem RSGPaper.QuarticSufficiency.satisfiable_has_system :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side))
  (w : RSGPaper.QuarticGraphSteps.Channel → RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.QuarticGraphSteps.Bit),
  RSGPaper.QuarticSufficiency.Satisfies clauses w →
    have B := RSGPaper.QuarticPalette.palette (RSGPaper.QuarticGuardTable.rules clauses);
    have G := RSGPaper.ColorRemovalAutomorphisms.baseGraph B;
    ∃ witness,
      RSGPaper.IsSystem G RSGPaper.IndexKind.full witness ∧
        ∀ (i : RSGPaper.IdxType G RSGPaper.IndexKind.full), ↑(witness i) ∈ RSGPaper.ColorRemovalAction.colored B := by sorry
