-- Prove2me | solution 1 for GroundTheory.LocalField.valuation_top_localClassFieldData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:53:05.061255+00:00
-- url     : https://prove2.me/submissions/d3eedd00-2b71-492a-bcd4-b8617328c6a1

import Mathlib
import Definitions.hex_24.hex_44.Def_GroundTheory_LocalFields_LocalAxiom
import Definitions.hex_94.hex_b1.Def_GroundTheory_LocalFields_LocalReciprocityLimitAbstract
import Definitions.hex_ea.hex_7c.Def_GroundTheory_LocalFields_LocalReciprocityFinite
import Theorems.hex_78.hex_3b.Thm_GroundTheory_LocalField_inertiaDegree_top_unramifiedDegree
import Theorems.hex_81.hex_af.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_valuation_pow
import Theorems.hex_82.hex_8b.Thm_GroundTheory_LocalField_Abstract_norm_self
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg



set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
namespace GroundTheory.LocalField
theorem _root_.solution
    (a : fixedModule Ωˣ ((⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω))) :
    (localClassFieldData K Ω).valuation ⊤ a =
      Multiplicative.ofAdd ((ord ((baseUnitsEquiv a : Kˣ) : K) : ℤ) : ℤ̂) := by
  have h := (localClassFieldData K Ω).valuation_pow ⊤ a
  rw [localClassFieldData_deg, inertiaDegree_top_unramifiedDegree, pow_one] at h
  rw [h]
  erw [norm_self]
  rfl
end GroundTheory.LocalField
