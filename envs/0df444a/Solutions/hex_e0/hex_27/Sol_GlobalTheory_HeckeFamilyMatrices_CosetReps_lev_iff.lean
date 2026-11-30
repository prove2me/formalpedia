-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.CosetReps.lev_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:09:10.999168+00:00
-- url     : https://prove2.me/submissions/d0654265-c11e-4b45-b63d-db7ad8b4dfb2

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CosetReps
open Matrix
namespace GlobalTheory.HeckeFamilyMatrices.CosetReps
theorem _root_.solution (N l : ℕ) (A : SL(2, ℤ)) : A ∈ Lev N l ↔
    ((mat A 0 0 : ℤ) : ZMod N) = 1 ∧ ((mat A 1 1 : ℤ) : ZMod N) = 1 ∧ ((mat A 1 0 : ℤ) : ZMod N) = 0 ∧
      ((mat A 1 0 : ℤ) : ZMod l) = 0 := by
  simp only [Lev, Subgroup.mem_inf, CongruenceSubgroup.Gamma1_mem, CongruenceSubgroup.Gamma0_mem, mat, and_assoc]
end GlobalTheory.HeckeFamilyMatrices.CosetReps
