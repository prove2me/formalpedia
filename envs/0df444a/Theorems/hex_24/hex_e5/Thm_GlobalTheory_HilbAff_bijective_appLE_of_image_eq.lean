-- Prove2me | Theorems.hex_24.hex_e5.Thm_GlobalTheory_HilbAff_bijective_appLE_of_image_eq
-- name    : GlobalTheory.HilbAff.bijective_appLE_of_image_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:56:18.842594+00:00
-- url     : https://prove2.me/theorems/24e5a6d3-c0bb-4d49-ab3c-15da4acafa2a
-- title:
--   Hilb Aff: bijective app LE of image eq
-- statement:
--   The Hilb Aff construction uses the bijective app LE of image eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertCoordinateMapRestrictBijective.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertCoordinateMapRestrictBijective.lean#L10-L16

import Mathlib
import Definitions.hex_da.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasicIff
import Definitions.hex_b8.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertCoordinateMapRestrictBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
open GlobalTheory GlobalTheory.HilbAff

theorem GlobalTheory.HilbAff.bijective_appLE_of_image_eq {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f]
    (U : Y.Opens) (V : X.Opens) (h : f ''ᵁ V = U) (e : V ≤ f ⁻¹ᵁ U) :
    Function.Bijective (f.appLE U V e).hom := by sorry
