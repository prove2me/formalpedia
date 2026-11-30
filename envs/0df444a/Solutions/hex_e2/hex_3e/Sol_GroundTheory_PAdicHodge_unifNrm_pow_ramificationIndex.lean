-- Prove2me | solution 1 for GroundTheory.PAdicHodge.unifNrm_pow_ramificationIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:06:24.584898+00:00
-- url     : https://prove2.me/submissions/58e5cd3c-4cf3-4059-b7fc-3f024332437b

import Mathlib
import Definitions.hex_14.hex_51.Def_GroundTheory_PAdicHodge_FieldOfNormsTower
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_9a.hex_d9.Def_GroundTheory_LocalFields_RamificationStructure
import Definitions.hex_12.hex_15.Def_GroundTheory_PAdicHodge_FieldOfNormsUpper
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Theorems.hex_e1.hex_75.Thm_GroundTheory_PAdicHodge_nrm_eq_unifNrm_zpow
import Theorems.hex_ed.hex_73.Thm_GroundTheory_LocalField_ord_algebraMap
import Theorems.hex_3b.hex_87.Thm_GroundTheory_LocalField_ord_uniformizer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable (F : IntermediateField K Ω) [FiniteDimensional K F]
namespace GroundTheory.PAdicHodge
theorem _root_.solution :
    unifNrm F ^ ramificationIndex K F = baseUnifNrm K Ω := by
  have hirr := (IsDiscreteValuationRing.exists_irreducible 𝒪[K]).choose_spec
  have hK0 : (baseUnif K : K) ≠ 0 := by
    intro h; exact hirr.ne_zero (Subtype.ext h)
  have hF0 : algebraMap K F (baseUnif K : K) ≠ 0 := (_root_.map_ne_zero _).mpr hK0
  have h := nrm_eq_unifNrm_zpow F hF0
  have hord : ord (baseUnif K : K) = 1 := ord_uniformizer hirr
  rw [ord_algebraMap, hord, mul_one, zpow_natCast] at h
  rw [baseUnifNrm, ← h]
  rfl
end GroundTheory.PAdicHodge
