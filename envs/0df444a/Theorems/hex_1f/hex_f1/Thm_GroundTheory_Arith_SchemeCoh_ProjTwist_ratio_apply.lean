-- Prove2me | Theorems.hex_1f.hex_f1.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ratio_apply
-- name    : GroundTheory.Arith.SchemeCoh.ProjTwist.ratio_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:24:45.366918+00:00
-- url     : https://prove2.me/theorems/1ff1717c-4c8b-4004-9a95-7078cf89f943
-- title:
--   Proj Twist: ratio apply
-- statement:
--   The Proj Twist construction uses the ratio apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/TwistingSheafCore.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/TwistingSheafCore.lean#L52-L54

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

theorem GroundTheory.Arith.SchemeCoh.ProjTwist.ratio_apply {u v : A} (hu : u ∈ 𝒜 1) (hv : v ∈ 𝒜 1) (x : Proj.basicOpen 𝒜 u) :
    (ratio 𝒜 hu hv).1 x = HomogeneousLocalization.mk ⟨1, ⟨v, hv⟩, ⟨u, hu⟩, x.2⟩ := by sorry
