-- Prove2me | Theorems.hex_0c.hex_70.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_homOfSection_app_f43ed8ff8b01
-- name    : P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_homOfSection_app_f43ed8ff8b01
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:13:49.081438+00:00
-- url     : https://prove2.me/theorems/0c70c05e-8ae2-53aa-9594-e1b06876e11f
-- title:
--   P2 M Ground Theory Heights  Heights Model Pullback Basis hom Of Section app f43ed8ff8b01: P2 M Ground Theory Heights  Heights Model Pullback Basis hom Of Section app f43ed8ff8b01
-- statement:
--   The P2 M Ground Theory Heights  Heights Model Pullback Basis hom Of Section app f43ed8ff8b01 construction uses the P2 M Ground Theory Heights  Heights Model Pullback Basis hom Of Section app f43ed8ff8b01 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PPullbackBasis.lean#L40-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PPullbackBasis.lean#L40-L49

import Mathlib
import Definitions.hex_6e.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PullbackBasis
import Definitions.hex_91.hex_a5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPullback
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_00.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PPullbackBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.Model.PullbackBasis
variable {X : Scheme.{u}}

theorem P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_homOfSection_app_f43ed8ff8b01 (N : X.Modules) {W : X.Opens} (hW : ⊤ ≤ W) (t : Γ(N, W)) (V : X.Opens)
    (r : Γ(X, V)) :
    (homOfSection N hW t).app V (unitFn V r) =
      r • (N.presheaf.map (homOfLE (le_top.trans hW : V ≤ W)).op).hom t := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Model».«PullbackBasis».«homOfSection_app» := P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_homOfSection_app_f43ed8ff8b01
