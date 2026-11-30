-- Prove2me | solution 1 for GroundTheory.LocalField.denseRange_localReciprocityLimit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:29:52.037474+00:00
-- url     : https://prove2.me/submissions/1d3f8bf8-db61-4a92-b90c-4fba6bff2b94

import Mathlib
import Definitions.hex_ea.hex_7c.Def_GroundTheory_LocalFields_LocalReciprocityFinite
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Theorems.hex_d2.hex_98.Thm_GroundTheory_LocalField_continuous_topAbelianizationEquiv
import Theorems.hex_08.hex_fe.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_denseRange_reciprocityLimit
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
open GroundTheory GroundTheory.LocalField
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
namespace GroundTheory.LocalField
theorem _root_.solution : DenseRange (localReciprocityLimit K Ω) := by
  haveI := isDiscreteModule_units (K := K) (Ω := Ω)
  have hd := (localClassFieldData K Ω).denseRange_reciprocityLimit (classFieldAxiom_units K Ω)
    (K := (⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)))
  have hd' : DenseRange (((localClassFieldData K Ω).reciprocityLimit (classFieldAxiom_units K Ω) ⊤) ∘
      (baseUnitsEquiv (K := K) (Ω := Ω)).symm) := by
    unfold DenseRange
    rw [Function.Surjective.range_comp (MulEquiv.surjective _)]
    exact hd
  have := DenseRange.comp (topAbelianizationEquiv K Ω).surjective.denseRange hd'
    continuous_topAbelianizationEquiv
  exact this
end GroundTheory.LocalField
