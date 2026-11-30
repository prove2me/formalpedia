-- Prove2me | Theorems.hex_05.hex_74.Thm_GlobalTheory_PinchPoints_spec_nonempty_iff
-- name    : GlobalTheory.PinchPoints.spec_nonempty_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:24:00.279678+00:00
-- url     : https://prove2.me/theorems/0574d28c-f43a-519c-89fa-ee2a72c3d871
-- title:
--   Pinch Points: spec nonempty iff
-- statement:
--   The Pinch Points construction uses the spec nonempty iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointsOfSchemeOverArtinianFibreProduct.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointsOfSchemeOverArtinianFibreProduct.lean#L35-L37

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

theorem GlobalTheory.PinchPoints.spec_nonempty_iff (R : CommRingCat.{0}) : Nonempty (Spec R) ↔ Nontrivial R := by sorry
