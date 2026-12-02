-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_pullbackStructureIso_inv_one_583cdd7a3be1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:14:59.743983+00:00
-- url     : https://prove2.me/submissions/30eae4a9-698d-41dd-af63-611b3aa082cf

import Mathlib
import Definitions.hex_6e.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PullbackBasis
import Definitions.hex_91.hex_a5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPullback
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_00.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PPullbackBasis
import Theorems.hex_06.hex_4f.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_bijective
import Theorems.hex_bb.hex_85.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_comp
import Theorems.hex_f9.hex_39.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_comp_hom
import Theorems.hex_bf.hex_34.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_res
import Theorems.hex_d1.hex_dc.Thm_GroundTheory_Arith_SchemeCoh_pullbackUnitIso_hom_one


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
variable {T Z : Scheme.{u}}
open GroundTheory.Arith.Etale (pullbackUnitApp pullbackUnitApp_res pullbackUnitApp_comp
  pullbackUnitApp_comp_hom pullbackUnitApp_bijective)
namespace GroundTheory.Heights₂.Heights.Model.PullbackBasis
theorem _root_.solution (g : T ⟶ Z) :
    (pullbackStructureIso g).inv.app (g ⁻¹ᵁ ⊤) (unitFn (g ⁻¹ᵁ ⊤) 1) =
      pullbackUnitApp g (structureModule Z) ⊤ (unitFn ⊤ 1) := by
  have h := GroundTheory.Arith.SchemeCoh.pullbackUnitIso_hom_one g
  have h2 := congrArg (fun φ => (Scheme.Modules.Hom.app φ ⊤).hom
      (pullbackUnitApp g (SheafOfModules.unit Z.ringCatSheaf) ⊤
        (GroundTheory.Arith.SchemeCoh.unitOne Z ⊤)))
    (pullbackStructureIso g).hom_inv_id
  exact (congrArg (fun x => (pullbackStructureIso g).inv.app ⊤ x) h).symm.trans h2
end GroundTheory.Heights₂.Heights.Model.PullbackBasis
