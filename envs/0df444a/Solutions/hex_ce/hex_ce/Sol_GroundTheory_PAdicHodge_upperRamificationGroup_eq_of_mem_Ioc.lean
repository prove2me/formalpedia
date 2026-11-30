-- Prove2me | solution 1 for GroundTheory.PAdicHodge.upperRamificationGroup_eq_of_mem_Ioc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:35:51.263586+00:00
-- url     : https://prove2.me/submissions/bb535424-4971-43e0-9104-b4d3807763bf

import Mathlib
import Definitions.hex_14.hex_51.Def_GroundTheory_PAdicHodge_FieldOfNormsTower
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_9a.hex_d9.Def_GroundTheory_LocalFields_RamificationStructure
import Definitions.hex_12.hex_15.Def_GroundTheory_PAdicHodge_FieldOfNormsUpper
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Theorems.hex_a8.hex_04.Thm_GroundTheory_LocalField_herbrandPsi_herbrandPhi
import Theorems.hex_fc.hex_81.Thm_GroundTheory_LocalField_herbrandPsi_strictMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.herbrandPsi_herbrandPhi



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
namespace GroundTheory.PAdicHodge
theorem _root_.solution (n : ℕ) {w : ℝ}
    (hw : w ∈ Set.Ioc (herbrandPhi K L n) (herbrandPhi K L (n + 1))) :
    upperRamificationGroup K L w = lowerRamificationGroup K L ((n : ℤ) + 1) := by
  rw [upperRamificationGroup, lowerRamificationGroupReal]
  congr 1
  have h1 : (n : ℝ) < herbrandPsi K L w := by
    rw [← herbrandPsi_herbrandPhi (K := K) (L := L) n]
    exact herbrandPsi_strictMono hw.1
  have h2 : herbrandPsi K L w ≤ (n : ℝ) + 1 := by
    rw [← herbrandPsi_herbrandPhi (K := K) (L := L) ((n : ℝ) + 1)]
    exact herbrandPsi_strictMono.monotone hw.2
  rw [Int.ceil_eq_iff]
  push_cast
  constructor <;> linarith
end GroundTheory.PAdicHodge
