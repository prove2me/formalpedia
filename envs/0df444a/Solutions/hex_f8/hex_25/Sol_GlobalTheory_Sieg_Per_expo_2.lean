-- Prove2me | solution 2 for GlobalTheory.Sieg.Per.expo
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:21:50.555484+00:00
-- url     : https://prove2.me/submissions/66c59da6-462d-4e7e-a107-65b0a92124e7

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_bd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitIndexAddIntVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.Sieg.Model
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.Per
theorem solution (c : ℕ) : ((c : ℤ) - (c : ℤ) ^ 2) / 2 = -((c.choose 2 : ℕ) : ℤ) := by 
  rw [Nat.choose_two_right]
  have h : 2 ∣ c * (c - 1) := (Nat.even_mul_pred_self c).two_dvd
  rcases h with ⟨k, hk⟩
  cases c with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel] at hk ⊢
    have hk' : ((n + 1 : ℕ) * n) / 2 = k := by rw [hk]; omega
    rw [hk']
    have hkZ : ((n : ℤ) + 1) * (n : ℤ) = 2 * (k : ℤ) := by exact_mod_cast hk
    have heq : ((n + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) ^ 2 = -(2 * (k : ℤ)) := by push_cast; linarith
    rw [heq]
    omega
