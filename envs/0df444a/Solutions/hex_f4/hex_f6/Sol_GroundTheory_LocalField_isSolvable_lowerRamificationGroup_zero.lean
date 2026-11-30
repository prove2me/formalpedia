-- Prove2me | solution 1 for GroundTheory.LocalField.isSolvable_lowerRamificationGroup_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T00:54:29.98277+00:00
-- url     : https://prove2.me/submissions/7be94751-fa2f-4d7e-854e-a778651f3ea7

import Mathlib
import Definitions.hex_9e.hex_97.Def_GroundTheory_LocalFields_RamificationUnits
import Definitions.hex_9a.hex_d9.Def_GroundTheory_LocalFields_RamificationStructure
import Theorems.hex_9f.hex_c1.Thm_GroundTheory_LocalField_isSolvable_lowerRamificationGroup_one
import Theorems.hex_e8.hex_d0.Thm_GroundTheory_LocalField_lowerRamificationGroup_antitone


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
open ValuativeRel IsLocalRing
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable (K L)
namespace GroundTheory.LocalField
theorem _root_.solution : Group.IsSolvable (lowerRamificationGroup K L 0) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  have := isSolvable_lowerRamificationGroup_one K L
  refine Group.isSolvable_of_ker_le_range
    (Subgroup.inclusion (lowerRamificationGroup_antitone K L zero_le_one))
    (inertiaToResidueUnits hϖ) ?_
  intro σ hσ
  rw [ker_inertiaToResidueUnits, Subgroup.mem_subgroupOf] at hσ
  exact ⟨⟨σ, hσ⟩, rfl⟩
end GroundTheory.LocalField
