-- Prove2me | Theorems.hex_0b.hex_31.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_upow_res
-- name    : GroundTheory.Arith.SchemeCoh.ProjTwist.upow_res
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:50:08.967693+00:00
-- url     : https://prove2.me/theorems/0b31c389-7b9f-540b-99c7-d42ea895c4c5
-- title:
--   Proj Twist: upow res
-- statement:
--   The Proj Twist construction uses the upow res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/TwistingSheafCore.lean#L116-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/TwistingSheafCore.lean#L116-L136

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

theorem GroundTheory.Arith.SchemeCoh.ProjTwist.upow_res {u v : A} (hu : u ∈ 𝒜 1) (hv : v ∈ 𝒜 1) (m : ℕ) :
    resM ((preMod (Proj 𝒜)).obj (twistingSheaf 𝒜 m))
        (inf_le_right : Proj.basicOpen 𝒜 u ⊓ Proj.basicOpen 𝒜 v ≤ Proj.basicOpen 𝒜 v)
        (upow 𝒜 hv m) =
      resR (inf_le_left : Proj.basicOpen 𝒜 u ⊓ Proj.basicOpen 𝒜 v ≤ Proj.basicOpen 𝒜 u)
          (ratio 𝒜 hu hv) ^ m •
        resM ((preMod (Proj 𝒜)).obj (twistingSheaf 𝒜 m))
          (inf_le_left : Proj.basicOpen 𝒜 u ⊓ Proj.basicOpen 𝒜 v ≤ Proj.basicOpen 𝒜 u)
          (upow 𝒜 hu m) := by sorry
