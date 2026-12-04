-- Prove2me | solution 1 for GroundTheory.PAdicHodge.APFData.isTowerFor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:42:02.19183+00:00
-- url     : https://prove2.me/submissions/8a24d870-712a-4b06-98ff-6cfc043e0f9a

import Mathlib
import Definitions.hex_65.hex_2c.Def_GroundTheory_PAdicHodge_FieldOfNormsAPF
import Definitions.hex_1e.hex_27.Def_GroundTheory_PAdicHodge_FieldOfNormsDef
import Theorems.hex_db.hex_62.Thm_GroundTheory_PAdicHodge_APFData_relNorm_eq_prod
import Theorems.hex_47.hex_ed.Thm_GroundTheory_PAdicHodge_upperField_le
import Theorems.hex_45.hex_2b.Thm_GroundTheory_PAdicHodge_upperField_mono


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
theorem _root_.solution (hinf : ¬ FiniteDimensional K L) : (d.tower hinf).IsTowerFor L where
  le n := upperField_le _
  exists_mem x hx := by
    obtain ⟨v, hv⟩ := exists_mem_upperField d.apf hx
    obtain ⟨m, hm⟩ := d.exists_le_u v
    exact ⟨m, upperField_mono hm hv⟩
  relNorm_eq n y hy := d.relNorm_eq_prod n hy
end GroundTheory.PAdicHodge.APFData
