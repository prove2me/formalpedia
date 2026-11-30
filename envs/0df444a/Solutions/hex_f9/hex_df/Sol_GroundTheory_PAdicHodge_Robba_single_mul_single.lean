-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Robba.single_mul_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:45:45.906525+00:00
-- url     : https://prove2.me/submissions/4bcd893c-d0fc-4d74-a20e-242840f672f7

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_95.hex_75.Thm_GroundTheory_PAdicHodge_Robba_coeff_single_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single

set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {K}
open GroundTheory.PAdicHodge.Robba
namespace GroundTheory.PAdicHodge.Robba
theorem _root_.solution (k l : ℤ) (c d : K) : single k c * single l d = single (k + l) (c * d) := by
  ext n
  rw [coeff_single_mul]
  simp only [coeff_single, Pi.single_apply, sub_eq_iff_eq_add]
  split_ifs with h1 h2 h2 <;> first | (exfalso; omega) | simp
end GroundTheory.PAdicHodge.Robba
