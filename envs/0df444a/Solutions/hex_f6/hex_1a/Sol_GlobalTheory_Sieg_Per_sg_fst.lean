-- Prove2me | solution 1 for GlobalTheory.Sieg.Per.sg_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:46:30.856598+00:00
-- url     : https://prove2.me/submissions/5daad028-5f89-4247-be50-a381013efa2a

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_bd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitIndexAddIntVector
import Theorems.hex_e4.hex_8a.Thm_GlobalTheory_Sieg_Per_isAdmissibleSmoothingFactor_add_intVector
import Theorems.hex_86.hex_07.Thm_GlobalTheory_Sieg_Per_sg_step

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
namespace GlobalTheory.Sieg.Per
theorem _root_.solution {c : ℕ} {x : Fin 2 → ℚ} (hx : admitted c x) (τ : ℍ) (k : ℤ) :
    sg c (fun i => x i + (![k, 0] : Fin 2 → ℤ) i) τ = sg c x τ := by
  induction k using Int.induction_on with
  | zero =>
    congr 1; funext i; fin_cases i <;> simp
  | succ k ih =>
    rw [← ih]
    exact sg_step (isAdmissibleSmoothingFactor_add_intVector hx _) (isAdmissibleSmoothingFactor_add_intVector hx _) τ (by simp; ring) (by simp)
  | pred k ih =>
    rw [← ih]
    exact (sg_step (isAdmissibleSmoothingFactor_add_intVector hx _) (isAdmissibleSmoothingFactor_add_intVector hx _) τ (by simp; ring) (by simp)).symm
end GlobalTheory.Sieg.Per
