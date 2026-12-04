-- Prove2me | solution 1 for GroundTheory.PAdicHodge.relNorm_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:44.573536+00:00
-- url     : https://prove2.me/submissions/7ffd6883-5d6c-4ac4-ad82-e4fa92fc25ac

import Mathlib
import Definitions.hex_65.hex_2c.Def_GroundTheory_PAdicHodge_FieldOfNormsAPF
import Definitions.hex_1e.hex_27.Def_GroundTheory_PAdicHodge_FieldOfNormsDef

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
variable {K : Type*} [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω}
namespace GroundTheory.PAdicHodge
theorem _root_.solution {E E' : IntermediateField K Ω} (h : E ≤ E') {y z : Ω} (hy : y ∈ E')
    (hz : z ∈ E') : relNorm h (y * z) = relNorm h y * relNorm h z := by
  letI := inclAlgebra h
  rw [relNorm_of_mem h (mul_mem hy hz), relNorm_of_mem h hy, relNorm_of_mem h hz]
  rw [← IntermediateField.coe_mul, ← map_mul]
  rfl
end GroundTheory.PAdicHodge
