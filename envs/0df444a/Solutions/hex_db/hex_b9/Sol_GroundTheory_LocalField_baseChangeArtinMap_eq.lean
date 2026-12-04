-- Prove2me | solution 1 for GroundTheory.LocalField.baseChangeArtinMap_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:08:40.530186+00:00
-- url     : https://prove2.me/submissions/ea733756-d790-41c5-8729-0cdcdc09188b

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_94.hex_b1.Def_GroundTheory_LocalFields_LocalReciprocityLimitAbstract
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
import Theorems.hex_73.hex_85.Thm_P2M_GroundTheory_LocalField_extendScalars_restrictScalars__981e08748a96
import Theorems.hex_ef.hex_f0.Thm_GroundTheory_LocalField_restrictAb_baseChangeArtinMap_eq_one
import Theorems.hex_77.hex_38.Thm_GroundTheory_LocalField_restrictAb_baseChangeArtinMap_uniformizer
import Theorems.hex_fe.hex_7b.Thm_GroundTheory_LocalField_eq_localArtinMap_of
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
  (E : IntermediateField K Ω) [FiniteDimensional K E]
attribute [local instance] isDiscreteModule_units
namespace GroundTheory.LocalField
theorem _root_.solution : baseChangeArtinMap K E = localArtinMap E Ω := by
  refine eq_localArtinMap_of (fun π hπ => restrictAb_baseChangeArtinMap_uniformizer E hπ) ?_
  intro L _ _ x hx
  obtain ⟨F, h, rfl⟩ : ∃ (F : IntermediateField K Ω) (h : E ≤ F),
      L = IntermediateField.extendScalars h :=
    ⟨_, _, (extendScalars_restrictScalars' E L).symm⟩
  have : FiniteDimensional K F :=
    (FiniteDimensional.trans K E (IntermediateField.extendScalars h) :)
  exact restrictAb_baseChangeArtinMap_eq_one h x hx
end GroundTheory.LocalField
