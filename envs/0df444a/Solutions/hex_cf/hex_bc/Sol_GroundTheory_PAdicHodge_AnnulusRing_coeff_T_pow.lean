-- Prove2me | solution 1 for GroundTheory.PAdicHodge.AnnulusRing.coeff_T_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T06:45:48.287644+00:00
-- url     : https://prove2.me/submissions/a927e631-5006-4a57-94b0-862ddae161be

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Definitions.hex_ec.hex_d1.Def_GroundTheory_PAdicHodge_RobbaPreparation
import Definitions.hex_af.hex_44.Def_GroundTheory_PAdicHodge_RobbaAnnulusBezout
import Theorems.hex_44.hex_6a.Thm_GroundTheory_PAdicHodge_AnnulusRing_coeff_mul
import Theorems.hex_35.hex_41.Thm_GroundTheory_PAdicHodge_Laurent_cmul_comm
import Theorems.hex_d2.hex_89.Thm_GroundTheory_PAdicHodge_Laurent_cmul_single_left
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_c6.hex_30.Thm_GroundTheory_PAdicHodge_Robba_coeff_mul
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent Polynomial
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.AnnulusRing
variable {I : Set ℝ} [Fact (∃ ρ ∈ I, 0 < ρ)]
namespace GroundTheory.PAdicHodge.AnnulusRing
theorem _root_.solution (n : ℕ) : ((T : AnnulusRing K I) ^ n).coeff = Pi.single (n : ℤ) 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, coeff_mul, ih, cmul_comm, show (T : AnnulusRing K I).coeff = Pi.single 1 1 from rfl,
      cmul_single_left]
    funext m
    simp only [Pi.single_apply, one_mul]
    split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; push_cast at *; omega)
end GroundTheory.PAdicHodge.AnnulusRing
