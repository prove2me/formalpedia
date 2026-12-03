-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Robba.isField_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:04:50.6253+00:00
-- url     : https://prove2.me/submissions/47cd4947-386b-4918-9380-893a60f72a3e

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Theorems.hex_0c.hex_9f.Thm_GroundTheory_PAdicHodge_Robba_isUnit_of_mem_bounded
import Theorems.hex_ab.hex_c6.Thm_GroundTheory_PAdicHodge_Robba_isUnit_iff_isUnit_bounded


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
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Robba
variable [IsDiscreteValuationRing (normInteger K)]
namespace GroundTheory.PAdicHodge.Robba
theorem _root_.solution : IsField (bounded K) where
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
  mul_comm := mul_comm
  mul_inv_cancel {x} hx := by
    have hx' : (x : Robba K) ≠ 0 := fun h => hx (Subtype.ext h)
    obtain ⟨hf, u, hu⟩ := isUnit_iff_isUnit_bounded.1 (isUnit_of_mem_bounded x.2 hx')
    refine ⟨↑u⁻¹, ?_⟩
    have : (⟨(x : Robba K), hf⟩ : bounded K) = x := rfl
    rw [← this, ← hu]
    exact u.mul_inv
end GroundTheory.PAdicHodge.Robba
