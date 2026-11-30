-- Prove2me | Theorems.hex_19.hex_5a.Thm_GlobalTheory_PinchPoints_ring_ext_of_isPullback
-- name    : GlobalTheory.PinchPoints.ring_ext_of_isPullback
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:18:24.496087+00:00
-- url     : https://prove2.me/theorems/195ae266-34c1-4bf8-90cb-3d5dbfd8a8e1
-- title:
--   Pinch Points: ring ext of is Pullback
-- statement:
--   The Pinch Points construction uses the ring ext of is Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointsOfSchemeOverArtinianFibreProduct.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointsOfSchemeOverArtinianFibreProduct.lean#L11-L14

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

theorem GlobalTheory.PinchPoints.ring_ext_of_isPullback {P R₁ R₂ R₀ : CommRingCat.{0}} {f₁ : P ⟶ R₁} {f₂ : P ⟶ R₂}
    {g₁ : R₁ ⟶ R₀} {g₂ : R₂ ⟶ R₀} (h : IsPullback f₁ f₂ g₁ g₂) (x y : P)
    (h₁ : f₁ x = f₁ y) (h₂ : f₂ x = f₂ y) : x = y := by sorry
