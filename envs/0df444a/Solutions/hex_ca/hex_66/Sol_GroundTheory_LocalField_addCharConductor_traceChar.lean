-- Prove2me | solution 1 for GroundTheory.LocalField.addCharConductor_traceChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:27:58.025495+00:00
-- url     : https://prove2.me/submissions/7bd825df-c019-4217-ab48-e43dd72a547e

import Mathlib
import Definitions.hex_f4.hex_29.Def_GroundTheory_LocalFields_Different
import Definitions.hex_a9.hex_b5.Def_GroundTheory_LocalFields_LocalFourierExistence
import Definitions.hex_8a.hex_39.Def_GroundTheory_LocalFields_LocalFourierTrace
import Theorems.hex_80.hex_71.Thm_GroundTheory_LocalField_isTrivialOn_traceChar_iff
import Theorems.hex_ac.hex_32.Thm_GroundTheory_LocalField_continuous_traceChar
import Theorems.hex_29.hex_3e.Thm_GroundTheory_LocalField_traceChar_ne_one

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
open ValuativeRel
open scoped nonZeroDivisors
attribute [local instance high] FaithfulSMul.to_isTorsionFree
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [ValuativeRel K] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension K L]
variable [TopologicalSpace K] [IsNonarchimedeanLocalField K] [FiniteDimensional K L]
variable {ψ : AddChar K Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
include hψ hψ1
variable [Algebra.IsSeparable K L]
namespace GroundTheory.LocalField
theorem _root_.solution :
    addCharConductor (traceChar L ψ) =
      (ramificationIndex K L : ℤ) * addCharConductor ψ - differentExponent K L := by
  have hc := continuous_traceChar (L := L) hψ hψ1
  have hne := traceChar_ne_one (L := L) hψ hψ1
  apply le_antisymm
  · exact (isTrivialOn_iff hc hne _).mp ((isTrivialOn_traceChar_iff hψ hψ1 _).mpr le_rfl)
  · exact (isTrivialOn_traceChar_iff hψ hψ1 _).mp (isTrivialOn_addCharConductor hc hne)
end GroundTheory.LocalField
