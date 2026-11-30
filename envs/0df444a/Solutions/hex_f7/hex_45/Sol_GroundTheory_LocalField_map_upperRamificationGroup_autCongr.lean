-- Prove2me | solution 1 for GroundTheory.LocalField.map_upperRamificationGroup_autCongr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:28:17.484299+00:00
-- url     : https://prove2.me/submissions/c54dca5d-5268-467d-b743-f65f7aa9b4ae

import Mathlib
import Definitions.hex_f4.hex_82.Def_GroundTheory_LocalFields_UpperNumbering
import Definitions.hex_5a.hex_b4.Def_GroundTheory_LocalFields_LubinTateTowerMaps
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Theorems.hex_88.hex_e8.Thm_GroundTheory_LocalField_map_lowerRamificationGroupReal_autCongr
import Theorems.hex_d7.hex_19.Thm_GroundTheory_LocalField_herbrandPsi_eq_of_algEquiv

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
open ValuativeRel IsDiscreteValuationRing
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {L₁ : Type*} [Field L₁] [ValuativeRel L₁] [TopologicalSpace L₁] [IsNonarchimedeanLocalField L₁]
  [Algebra K L₁] [ValuativeExtension K L₁] [FiniteDimensional K L₁]
  {L₂ : Type*} [Field L₂] [ValuativeRel L₂] [TopologicalSpace L₂] [IsNonarchimedeanLocalField L₂]
  [Algebra K L₂] [ValuativeExtension K L₂] [FiniteDimensional K L₂]
namespace GroundTheory.LocalField
theorem _root_.solution (e : L₁ ≃ₐ[K] L₂) (v : ℝ) :
    (upperRamificationGroup K L₁ v).map (e.autCongr : (L₁ ≃ₐ[K] L₁) →* (L₂ ≃ₐ[K] L₂)) =
      upperRamificationGroup K L₂ v := by
  rw [upperRamificationGroup, upperRamificationGroup, herbrandPsi_eq_of_algEquiv e,
    map_lowerRamificationGroupReal_autCongr]
end GroundTheory.LocalField
