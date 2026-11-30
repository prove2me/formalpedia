-- Prove2me | Theorems.hex_1b.hex_13.Thm_RSGPaper_QuarticContractedHyperplane_literal_membership
-- name    : RSGPaper.QuarticContractedHyperplane.literal_membership
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T11:07:29.230881+00:00
-- url     : https://prove2.me/theorems/1b13f5ff-a93d-5368-9b62-e360bb55e8c7
-- title:
--   Membership in the literal-contracted tensor span
-- statement:
--   For a signed real-slot literal, membership in the contracted third-derivative span is determined by the core orthogonality condition and membership of the auxiliary projection in the corresponding auxiliary image.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2, Theorem 5.2 and Appendix B. https://hexagonmath.org/2611.01261v2

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface

set_option autoImplicit false

theorem RSGPaper.QuarticContractedHyperplane.literal_membership :
∀ {side : ℕ} (p : RSGPaper.QuarticSliceRead.Potential side),
  RSGPaper.QuarticDataTensor.HomogeneousBound p →
    ∀ (weight : RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.BooleanMonomials.Bit),
      RSGPaper.QuarticSliceRead.QuarticEntries p weight →
        ∀ (slot : RSGPaper.QuarticChannelLayout.Slot side) (negative : Bool) (x : RSGPaper.QuarticSliceRead.Data side),
          have u := RSGPaper.QuarticLiteralDirection.literal slot negative;
          x ∈ RSGPaper.QuarticCoreHyperplane.contracted p u ↔
            RSGPaper.CubicGauge.dot u x = 0 ∧
              (RSGPaper.QuarticCoreProjection.auxPart side) x ∈ RSGPaper.QuarticCoreHyperplane.contracted p u := by sorry
