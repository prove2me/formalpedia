-- Prove2me | Theorems.hex_42.hex_89.Thm_GroundTheory_Arith_Modular_awayToSection_one_fromZero
-- name    : GroundTheory.Arith.Modular.awayToSection_one_fromZero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T17:31:36.416226+00:00
-- url     : https://prove2.me/theorems/4289184c-3a65-509b-804b-fecc57969126
-- title:
--   Modular: away To Section one from Zero
-- statement:
--   The Modular construction uses the away To Section one from Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassGenus.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassGenus.lean#L21-L28

import Mathlib
import Definitions.hex_b7.hex_35.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassCechCurve
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Definitions.hex_06.hex_ec.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjTwistLeray
import Definitions.hex_7b.hex_25.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassGenus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace GroundTheory.Arith.SchemeCoh
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Modular
variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

theorem GroundTheory.Arith.Modular.awayToSection_one_fromZero (z : 𝒜 0) :
    Proj.awayToSection 𝒜 1 (HomogeneousLocalization.fromZeroRingHom 𝒜 _ z) =
      (Proj 𝒜).presheaf.map (homOfLE le_top).op
        ((Proj.toSpecZero 𝒜).appTop ((Scheme.ΓSpecIso _).inv z)) := by sorry
