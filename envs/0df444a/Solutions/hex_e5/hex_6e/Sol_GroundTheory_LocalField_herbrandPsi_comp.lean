-- Prove2me | solution 1 for GroundTheory.LocalField.herbrandPsi_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:57.459159+00:00
-- url     : https://prove2.me/submissions/e35e01cb-c754-43cd-9be3-0a8d58d92da5

import Mathlib
import Definitions.hex_da.hex_e7.Def_GroundTheory_LocalFields_HerbrandFunction
import Definitions.hex_53.hex_48.Def_GroundTheory_LocalFields_LowerIndexQuotient
import Definitions.hex_f4.hex_82.Def_GroundTheory_LocalFields_UpperNumbering
import Theorems.hex_31.hex_ea.Thm_GroundTheory_LocalField_herbrandPhi_comp
import Theorems.hex_d7.hex_10.Thm_GroundTheory_LocalField_herbrandPhi_herbrandPsi
import Theorems.hex_d5.hex_67.Thm_GroundTheory_LocalField_herbrandPsi_eq_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.herbrandPhi_herbrandPsi



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsGalois K L] (M : IntermediateField K L) [IsGalois K M]
namespace GroundTheory.LocalField
theorem _root_.solution (v : ℝ) :
    herbrandPsi M L (herbrandPsi K M v) = herbrandPsi K L v := by
  symm
  rw [herbrandPsi_eq_iff, ← herbrandPhi_comp M, herbrandPhi_herbrandPsi, herbrandPhi_herbrandPsi]
end GroundTheory.LocalField
