-- Prove2me | Theorems.hex_2f.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_pullSectionOn_sum_res_8f1f77e2d00f
-- name    : P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_pullSectionOn_sum_res_8f1f77e2d00f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:13:52.082672+00:00
-- url     : https://prove2.me/theorems/2fbcfc82-5dfa-5ea3-a63e-665a1e0bbdc7
-- title:
--   P2 M Ground Theory Heights  Heights Model Pullback Basis pull Section On sum res 8f1f77e2d00f: P2 M Ground Theory Heights  Heights Model Pullback Basis pull Section On sum res 8f1f77e2d00f
-- statement:
--   The P2 M Ground Theory Heights  Heights Model Pullback Basis pull Section On sum res 8f1f77e2d00f construction uses the P2 M Ground Theory Heights  Heights Model Pullback Basis pull Section On sum res 8f1f77e2d00f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PPullbackBasis.lean#L189-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PPullbackBasis.lean#L189-L197

import Mathlib
import Definitions.hex_6e.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PullbackBasis
import Definitions.hex_91.hex_a5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPullback
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_00.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PPullbackBasis
import Theorems.hex_06.hex_4f.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_bijective
import Theorems.hex_bb.hex_85.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_comp
import Theorems.hex_f9.hex_39.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_comp_hom
import Theorems.hex_bf.hex_34.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_res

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
variable {S T Y Z : Scheme.{u}}
open GroundTheory.Arith.Etale (pullbackUnitApp pullbackUnitApp_res pullbackUnitApp_comp
  pullbackUnitApp_comp_hom pullbackUnitApp_bijective)

theorem P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_pullSectionOn_sum_res_8f1f77e2d00f (j : Y ⟶ Z) (N : Z.Modules) {O V : Z.Opens} (h : V ≤ O) {n : ℕ}
    (t : Fin n → Γ(N, O)) (r : Fin n → Γ(Z, V)) :
    pullSectionOn j N V (∑ i, r i • (N.presheaf.map (homOfLE h).op).hom (t i)) =
      ∑ i, (j.app V).hom (r i) • (((Scheme.Modules.pullback j).obj N).presheaf.map
        (homOfLE ((Opens.map j.base).monotone h)).op).hom (pullSectionOn j N O (t i)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Model».«PullbackBasis».«pullSectionOn_sum_res» := P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_pullSectionOn_sum_res_8f1f77e2d00f
