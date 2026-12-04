-- Prove2me | solution 1 for GroundTheory.PAdicHodge.APFData.relNorm_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:10:11.372589+00:00
-- url     : https://prove2.me/submissions/888cea7b-1951-4c47-8f9e-46c4b6c74732

import Mathlib
import Definitions.hex_65.hex_2c.Def_GroundTheory_PAdicHodge_FieldOfNormsAPF
import Definitions.hex_1e.hex_27.Def_GroundTheory_PAdicHodge_FieldOfNormsDef
import Theorems.hex_47.hex_2d.Thm_GroundTheory_PAdicHodge_relNorm_eq_prod_of_isGalois
import Theorems.hex_9f.hex_90.Thm_GroundTheory_PAdicHodge_APFData_mem_H_iff
import Theorems.hex_12.hex_9b.Thm_GroundTheory_PAdicHodge_APFData_prod_T_eq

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
open GroundTheory.LocalField ValuativeRel Filter Topology IntermediateField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [IsGalois K Ω]
  {L : IntermediateField K Ω} [IsGalois K L]
open GroundTheory.PAdicHodge.APFData
variable (d : APFData L)
namespace GroundTheory.PAdicHodge.APFData
theorem _root_.solution (n : ℕ) {y : Ω} (hy : y ∈ (d.F (n + 1) : IntermediateField K Ω)) :
    relNorm (d.F_le n) y = ∏ σ ∈ d.T n, σ y := by
  rw [d.prod_T_eq n hy]
  exact relNorm_eq_prod_of_isGalois (d.F_le n) (d.H n) (d.mem_H_iff n) hy
end GroundTheory.PAdicHodge.APFData
