-- Prove2me | Theorems.hex_3d.hex_c5.Thm_GlobalTheory_PinchPoints_spec_subsingleton_of_artinian
-- name    : GlobalTheory.PinchPoints.spec_subsingleton_of_artinian
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:18:32.072006+00:00
-- url     : https://prove2.me/theorems/3dc58d58-ded8-4fc1-9ab9-6a066a47252e
-- title:
--   Pinch Points: spec subsingleton of artinian
-- statement:
--   The Pinch Points construction uses the spec subsingleton of artinian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointsOfSchemeOverArtinianFibreProduct.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointsOfSchemeOverArtinianFibreProduct.lean#L29-L33

import Mathlib
import Definitions.hex_d1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointsOfSchemeOverArtinianFibreProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.PinchPoints

theorem GlobalTheory.PinchPoints.spec_subsingleton_of_artinian (P : CommRingCat.{0}) [IsLocalRing P] [IsArtinianRing P] :
    Subsingleton (Spec P) := by sorry
