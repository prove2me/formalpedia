-- Prove2me | Theorems.hex_3d.hex_c4.Thm_GroundTheory_Arith_SchemeCoh_ProjScheme_isCoherent_pushforward
-- name    : GroundTheory.Arith.SchemeCoh.ProjScheme.isCoherent_pushforward
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:28:43.441045+00:00
-- url     : https://prove2.me/theorems/3dc485cc-2e8e-5016-9ef2-f57bb2878805
-- title:
--   Proj Scheme: is Coherent pushforward
-- statement:
--   The Proj Scheme construction uses the is Coherent pushforward property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/Immersion.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/Immersion.lean#L31-L33

import Mathlib
import Definitions.hex_65.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafAlt
import Definitions.hex_5d.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_Generation
import Definitions.hex_91.hex_a5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPullback
import Definitions.hex_b6.hex_79.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPush
import Definitions.hex_2d.hex_d0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionProj
import Definitions.hex_93.hex_45.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionCech
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
import Definitions.hex_37.hex_41.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_Immersion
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjScheme
variable {A : Type u} [CommRing A] {n : ℕ} {X : Scheme.{u}} (i : X ⟶ projectiveSpace A n)
  [IsClosedImmersion i]

theorem GroundTheory.Arith.SchemeCoh.ProjScheme.isCoherent_pushforward {F : X.Modules} (hF : IsCoherent F) :
    IsCoherent ((Scheme.Modules.pushforward i).obj F) := by sorry
