-- Prove2me | Theorems.hex_25.hex_11.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_basicOpen_ratio
-- name    : GroundTheory.Arith.SchemeCoh.ProjTwist.basicOpen_ratio
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:22:01.955274+00:00
-- url     : https://prove2.me/theorems/25116e22-7ebb-5845-9d4a-e8e1a6ef920a
-- title:
--   Proj Twist: basic Open ratio
-- statement:
--   The Proj Twist construction uses the basic Open ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/TwistingSheafCore.lean#L62-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/TwistingSheafCore.lean#L62-L89

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_06.hex_ec.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjTwistLeray
import Definitions.hex_7f.hex_ce.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory MvPolynomial
universe u
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjTwist
variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {𝒜}

theorem GroundTheory.Arith.SchemeCoh.ProjTwist.basicOpen_ratio {u v : A} (hu : u ∈ 𝒜 1) (hv : v ∈ 𝒜 1) :
    (Proj 𝒜).basicOpen (ratio 𝒜 hu hv) = Proj.basicOpen 𝒜 u ⊓ Proj.basicOpen 𝒜 v := by sorry
