-- Prove2me | Theorems.hex_36.hex_81.Thm_GlobalTheory_CompanionTheory_Ggeo_germ_vanish_of_generic_dominated
-- name    : GlobalTheory.CompanionTheory.Ggeo.germ_vanish_of_generic_dominated
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:20:49.804157+00:00
-- url     : https://prove2.me/theorems/36812ea4-e058-4320-9c1d-f07c17e0c9f8
-- title:
--   Ggeo: germ vanish of generic dominated
-- statement:
--   The Ggeo construction uses the germ vanish of generic dominated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericVanishingStalkVanishing.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericVanishingStalkVanishing.lean#L7-L8

import Mathlib
import Definitions.hex_bd.hex_09.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GermVanishesOfGenericVanishing
import Definitions.hex_56.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericVanishingStalkVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo

theorem GlobalTheory.CompanionTheory.Ggeo.germ_vanish_of_generic_dominated : ∀ (X : Scheme.{0}) [IsReduced X] (Ω O : Type) [Field Ω] [CommRing O] (ξ : Spec (CommRingCat.of Ω) ⟶ X), (∀ q : X, ξ (IsLocalRing.closedPoint Ω) ⤳ q) → ∀ (s₀ : X ⟶ Spec (CommRingCat.of O)) (gm : O →+* Ω), ξ ≫ s₀ = Spec.map (CommRingCat.ofHom gm) → ∀ (x : X) (a : O), gm a = 0 → (Spec.preimage (X.fromSpecStalk x ≫ s₀)).hom a = 0 := by sorry
