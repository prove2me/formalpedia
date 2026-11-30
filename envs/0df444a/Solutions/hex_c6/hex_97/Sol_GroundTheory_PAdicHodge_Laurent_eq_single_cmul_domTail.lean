-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.eq_single_cmul_domTail
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:32:49.139555+00:00
-- url     : https://prove2.me/submissions/543c260c-274e-4990-b5ff-011c16a39e70

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Theorems.hex_d2.hex_89.Thm_GroundTheory_PAdicHodge_Laurent_cmul_single_left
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
theorem _root_.solution {N : ℤ} (hN : a N ≠ 0) :
    a = cmul (Pi.single N (a N)) (Pi.single 0 1 + domTail a N) := by
  rw [cmul_single_left]
  funext n
  simp only [Pi.add_apply, domTail, Pi.single_apply]
  by_cases hn : n - N = 0
  · have : n = N := by omega
    subst this; simp
  · simp only [if_neg hn, zero_add, sub_add_cancel]
    field_simp
end GroundTheory.PAdicHodge.Laurent
