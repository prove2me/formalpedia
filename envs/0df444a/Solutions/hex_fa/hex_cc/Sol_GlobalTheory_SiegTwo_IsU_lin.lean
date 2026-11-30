-- Prove2me | solution 1 for GlobalTheory.SiegTwo.IsU.lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:56:45.782047+00:00
-- url     : https://prove2.me/submissions/c80ce2f9-7ace-41ff-a355-bc58db0b6c91

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableAtGP
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Definitions.hex_db.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficients
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_43.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisActionSiegelUnitInTower
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsupp
import Theorems.hex_3d.hex_cf.Thm_GlobalTheory_SiegTwo_gen_mem
import Theorems.hex_c4.hex_93.Thm_GlobalTheory_SiegTwo_hol_frac
import Theorems.hex_23.hex_dc.Thm_GlobalTheory_SiegTwo_dc_lin
import Theorems.hex_23.hex_13.Thm_GlobalTheory_SiegTwo_one_mem_jets
import Theorems.hex_e6.hex_04.Thm_GlobalTheory_QFam_HasQ_const_mul
import Theorems.hex_bb.hex_ff.Thm_GlobalTheory_SiegQ_lin_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.SiegQ GlobalTheory.Sieg.DlogOne GlobalTheory.Sieg.Model Filter
open GlobalTheory GlobalTheory.SiegTwo
variable {M : ℕ} {A : ℤ} {v : ℂ}
namespace GlobalTheory.SiegTwo
namespace IsU
theorem _root_.solution (hv : ‖v‖ = 1) {j : ℤ} {e : ℕ} (he : 0 < e) (hd : (M : ℤ) ∣ e - A * j) :
    IsU M A v (fun z => 1 - v ^ j * z ^ e) (fun z => -j * (v ^ j * z ^ e / (1 - v ^ j * z ^ e))) := by
  have hw : ‖v ^ j‖ ≤ 1 := by simp [hv]
  refine ⟨by unfold Hol; fun_prop, (hol_frac hw he).const_mul _, fun z hz => lin_ne_zero hw he hz, by simp [he.ne'],
    by simp [he.ne'], fun n => ?_⟩
  rw [dc_lin hw _ he]
  refine sub_mem ?_ ?_ <;> split_ifs with h
  · subst h; exact one_mem_jets
  · exact zero_mem _
  · subst h; exact gen_mem hd
  · exact zero_mem _
end IsU
end GlobalTheory.SiegTwo
