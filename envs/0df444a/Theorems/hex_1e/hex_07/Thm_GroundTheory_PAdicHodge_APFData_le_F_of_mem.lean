-- Prove2me | Theorems.hex_1e.hex_07.Thm_GroundTheory_PAdicHodge_APFData_le_F_of_mem
-- name    : GroundTheory.PAdicHodge.APFData.le_F_of_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:09.635635+00:00
-- url     : https://prove2.me/theorems/1e07d3d5-aebb-5c01-a62c-38df5dbd533c
-- title:
--   APFData: le F of mem
-- statement:
--   The APFData construction uses the le F of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsAPF.lean#L398-L398
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsAPF.lean#L398-L398

import Mathlib
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_61.hex_6f.Def_GroundTheory_PAdicHodge_FieldOfNormsLocal
import Definitions.hex_56.hex_01.Def_GroundTheory_LocalFields_ExamplesCharZero
import Definitions.hex_65.hex_2c.Def_GroundTheory_PAdicHodge_FieldOfNormsAPF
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
open GroundTheory.PAdicHodge.APFData
variable {L : IntermediateField K Ω} [IsGalois K L] (d : APFData L)

theorem GroundTheory.PAdicHodge.APFData.le_F_of_mem (n : ℕ) : (d.F n : IntermediateField K Ω) ≤ L := by sorry
