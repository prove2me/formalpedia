-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.CocBound.dvd_trace_sub_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:44:10.316512+00:00
-- url     : https://prove2.me/submissions/c74ae297-c9bc-4206-a425-6da4d11db0fc

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_cf.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTwInv
import Definitions.hex_69.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankCocyclesAddTwistedInvariantLeExtensionStatement
import Definitions.hex_86.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankCocycleExtensionLeOrderThreeRelationAddStatement
import Definitions.hex_98.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankOrderThreeRelationAddTwistedInvariantLeStatement
import Definitions.hex_56.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankTwistedLeftInvariantMulOfFreeActionStatement
import Definitions.hex_1a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankEichlerShimuraCocyclesLeGamma1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial
open scoped MatrixGroups
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CocBound
namespace GlobalTheory.HeckeFamilyMatrices.CocBound
theorem _root_.solution (N : ℕ) (x g : SL(2, ℤ)) (h : x * g * x⁻¹ ∈ CongruenceSubgroup.Gamma1 N) :
    (N : ℤ) ∣ (mat g).trace - 2 := by
  rw [CongruenceSubgroup.Gamma1_mem] at h
  have ht : (mat (x * g * x⁻¹)).trace = (mat g).trace := by
    change (mat (x * g) * mat x⁻¹).trace = _
    rw [Matrix.trace_mul_comm]
    change (mat (x⁻¹ * (x * g))).trace = _
    rw [inv_mul_cancel_left]
  rw [← ht, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.trace_fin_two]
  push_cast
  rw [h.1, h.2.1]
  norm_num
end GlobalTheory.HeckeFamilyMatrices.CocBound
