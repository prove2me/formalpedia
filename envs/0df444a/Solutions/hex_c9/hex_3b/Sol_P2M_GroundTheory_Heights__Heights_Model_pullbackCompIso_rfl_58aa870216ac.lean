-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_pullbackCompIso_rfl_58aa870216ac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:44:53.641895+00:00
-- url     : https://prove2.me/submissions/09c8d095-5c90-47e4-9a3e-5f5ee410ce2a

import Mathlib
import Definitions.hex_e0.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadGlue
import Definitions.hex_25.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsIsoGlueTwo
import Definitions.hex_04.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PVectorBundleLocal
import Definitions.hex_80.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadBundle
import Definitions.hex_b9.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_GlueCoherence
import Definitions.hex_bf.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadGlue
import Theorems.hex_3b.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_Model_pullbackIsoAlong_refl_4b91b8287c9c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_Model_pullbackIsoAlong_refl_4b91b8287c9c



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace GroundTheory.Heights₂.Heights.Model
theorem _root_.solution {T Y Z : Scheme.{0}} (g : T ⟶ Y) (h : Y ⟶ Z) (M : Z.Modules) :
    pullbackCompIso (rfl : g ≫ h = g ≫ h) (Iso.refl ((Scheme.Modules.pullback h).obj M)) =
      ((Scheme.Modules.pullbackComp g h).app M).symm := by
  ext1
  simp [pullbackCompIso, Scheme.Modules.pullbackCongr]
end GroundTheory.Heights₂.Heights.Model
