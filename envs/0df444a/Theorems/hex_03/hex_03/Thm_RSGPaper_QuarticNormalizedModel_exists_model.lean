-- Prove2me | Theorems.hex_03.hex_03.Thm_RSGPaper_QuarticNormalizedModel_exists_model
-- name    : RSGPaper.QuarticNormalizedModel.exists_model
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T11:07:31.335692+00:00
-- url     : https://prove2.me/theorems/0303eef3-4fa1-58be-a1ac-cca581b409c3
-- title:
--   Normalizing a root-fixing quartic profile
-- statement:
--   A root-fixing primary profile satisfying the canonical guard laws admits a normalization with the prescribed quartic potential and quadratic first and second components, along with the exact clause guard equations.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2, Theorem 5.2 and Appendix B. https://hexagonmath.org/2611.01261v2

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface

set_option autoImplicit false

theorem RSGPaper.QuarticNormalizedModel.exists_model :
∀ {side : ℕ} {clauses : List (RSGPaper.QuarticGuardTable.Clause side)} {channel : RSGPaper.QuarticGraphSteps.Channel}
  {copy : Bool}
  {f :
    RSGPaper.Profile (RSGPaper.QuarticCanonicalProfiles.posWidth side)
      (RSGPaper.QuarticCanonicalProfiles.labWidth side)},
  RSGPaper.QuarticGuardLaws.Holds clauses channel copy (RSGPaper.QuarticCanonicalProfiles.decode f) →
    f 0 = 0 → Nonempty (RSGPaper.QuarticNormalizedModel.Model clauses channel copy f) := by sorry
