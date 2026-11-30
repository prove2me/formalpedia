-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.splitS_add_splitB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:36:33.779939+00:00
-- url     : https://prove2.me/submissions/edf460ea-dd16-4e57-bf34-a3085d4252b4

import Mathlib
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Theorems.hex_5a.hex_4d.Thm_GroundTheory_PAdicHodge_TeichLift_ofCoeff_add_of_disjoint
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_00.hex_65.Thm_GroundTheory_PAdicHodge_TeichLift_ofCoeff_coeff
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (θ : ℝ) (x : Γ) : T.splitS θ x + T.splitB θ x = x := by
  rw [splitS, splitB, T.ofCoeff_add_of_disjoint (fun n => by split_ifs <;> simp)]
  conv_rhs => rw [← T.ofCoeff_coeff x]
  congr 1; funext n; simp only [Pi.add_apply]; split_ifs <;> simp
end GroundTheory.PAdicHodge.TeichLift
