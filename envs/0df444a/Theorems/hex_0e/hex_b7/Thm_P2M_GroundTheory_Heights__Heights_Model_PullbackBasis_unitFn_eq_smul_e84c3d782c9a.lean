-- Prove2me | Theorems.hex_0e.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_unitFn_eq_smul_e84c3d782c9a
-- name    : P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_unitFn_eq_smul_e84c3d782c9a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:13:51.524162+00:00
-- url     : https://prove2.me/theorems/0eb75649-38a8-5acf-a03e-872d8b8ebb30
-- title:
--   P2 M Ground Theory Heights  Heights Model Pullback Basis unit Fn eq smul e84c3d782c9a: P2 M Ground Theory Heights  Heights Model Pullback Basis unit Fn eq smul e84c3d782c9a
-- statement:
--   The P2 M Ground Theory Heights  Heights Model Pullback Basis unit Fn eq smul e84c3d782c9a construction uses the P2 M Ground Theory Heights  Heights Model Pullback Basis unit Fn eq smul e84c3d782c9a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PPullbackBasis.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PPullbackBasis.lean#L21-L22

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

theorem P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_unitFn_eq_smul_e84c3d782c9a (V : X.Opens) (r : Γ(X, V)) : unitFn V r = r • unitFn V 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Model».«PullbackBasis».«unitFn_eq_smul» := P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_unitFn_eq_smul_e84c3d782c9a
