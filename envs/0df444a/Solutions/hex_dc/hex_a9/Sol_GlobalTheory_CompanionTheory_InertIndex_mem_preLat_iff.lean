-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InertIndex.mem_preLat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:22:12.579551+00:00
-- url     : https://prove2.me/submissions/4dd3bf11-bac0-44b9-a862-239c7293e592

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_2a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexUpLatEqProd
import Definitions.hex_b0.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_LatticeIndexOfSmith
import Theorems.hex_8a.hex_f7.Thm_GlobalTheory_CompanionTheory_InertIndex_mem_boxLat
import Theorems.hex_ff.hex_50.Thm_GlobalTheory_CompanionTheory_InertIndex_mem_intL_iff
import Theorems.hex_75.hex_14.Thm_GlobalTheory_CompanionTheory_InertIndex_vecMul_mem_intV
import Theorems.hex_45.hex_a8.Thm_GlobalTheory_CompanionTheory_InertIndex_v_zpow
import Theorems.hex_6d.hex_10.Thm_GlobalTheory_BorelUMod_UpLatIndex_mem_ordBall
import Theorems.hex_c8.hex_d3.Thm_GlobalTheory_InertZeta_mem_intV
import Theorems.hex_10.hex_ce.Thm_GlobalTheory_InertZeta_mem_preLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UG Matrix GlobalTheory.InertZeta GlobalTheory.BorelUMod.UpLatIndex
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertIndex
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
namespace GlobalTheory.CompanionTheory.InertIndex
theorem _root_.solution {ϖ : L} (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ)) {d : Fin n → ℤ}
    {a b b' : Matrix (Fin n) (Fin n) L} (hb : IsInt b) (hb' : IsInt b') (eb : b * b' = 1) (r : Fin n → L) :
    r ∈ preLat (a * Matrix.diagonal (fun i => ϖ ^ d i) * b) ↔ r ᵥ* a ∈ boxLat L (fun i => -d i) := by
  have h0 : ϖ ≠ 0 := fun e => by
    rw [e, map_zero] at hϖ; exact WithZero.exp_ne_zero hϖ.symm
  have key : ∀ s : Fin n → L, s ᵥ* Matrix.diagonal (fun i => ϖ ^ d i) ∈ intV L n ↔
      s ∈ boxLat L (fun i => -d i) := fun s => by
    rw [mem_intV, mem_boxLat]
    refine forall_congr' fun i => ?_
    rw [Matrix.vecMul_diagonal, mem_intL_iff, mem_ordBall, map_mul, v_zpow hϖ, neg_neg]
    have e : WithZero.exp (d i) = 1 * (WithZero.exp (-d i))⁻¹ := by rw [WithZero.exp_neg, inv_inv, one_mul]
    rw [e, le_mul_inv_iff₀ (zero_lt_iff.2 WithZero.exp_ne_zero)]
  have hr : r ∈ preLat (a * Matrix.diagonal (fun i => ϖ ^ d i) * b) ↔
      r ᵥ* (a * Matrix.diagonal (fun i => ϖ ^ d i) * b) ∈ intV L n := by
    rw [mem_preLat, mem_intV]
  rw [hr, ← key, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  refine ⟨fun h => ?_, fun h => vecMul_mem_intV hb h⟩
  have := vecMul_mem_intV hb' h
  rwa [Matrix.vecMul_vecMul, eb, Matrix.vecMul_one] at this
end GlobalTheory.CompanionTheory.InertIndex
