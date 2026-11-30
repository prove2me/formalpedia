-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.ConvergesAt.of_support_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:37:16.935024+00:00
-- url     : https://prove2.me/submissions/69b89468-fd5f-416b-accc-00e6562ea44d

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Theorems.hex_55.hex_61.Thm_GroundTheory_PAdicHodge_Laurent_weight_le_of_support_le
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a b : ℤ → K} {ρ : ℝ}
namespace GroundTheory.PAdicHodge.Laurent
namespace ConvergesAt
theorem _root_.solution {N : ℤ} (hsupp : ∀ n, N < n → a n = 0) (h : ConvergesAt a ρ)
    (hρ : 0 < ρ) {ρ' : ℝ} (hle : ρ ≤ ρ') : ConvergesAt a ρ' := by
  have hρ' : 0 < ρ' := hρ.trans_le hle
  refine squeeze_zero (fun n => by positivity) (weight_le_of_support_le hsupp hρ hle) ?_
  simpa using h.mul_const ((ρ' / ρ) ^ N)
end ConvergesAt
end GroundTheory.PAdicHodge.Laurent
