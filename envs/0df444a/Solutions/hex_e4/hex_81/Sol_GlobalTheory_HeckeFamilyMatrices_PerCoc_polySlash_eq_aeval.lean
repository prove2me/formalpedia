-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.PerCoc.polySlash_eq_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:43:34.512751+00:00
-- url     : https://prove2.me/submissions/043a2154-2a1c-4154-9a3d-750d4feeead8

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_dc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromISlashChangeOfVariablesStatement
import Definitions.hex_1d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerPeriodCocycleMemCocyclesAndEq
import Theorems.hex_32.hex_10.Thm_GlobalTheory_HeckeFamilyMatrices_PerCoc_polySlash_apply
import Theorems.hex_4a.hex_35.Thm_GlobalTheory_HeckeFamilyMatrices_PerCoc_homogenize_eq_sum
import Theorems.hex_d9.hex_d2.Thm_GlobalTheory_EichlerChange_polySlash_apply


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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.PerCoc
namespace GlobalTheory.HeckeFamilyMatrices.PerCoc
theorem _root_.solution (w : ℕ) (g : Matrix (Fin 2) (Fin 2) ℤ) (p : ℂ[X]) :
    slP w g p = MvPolynomial.aeval
      ![C ((g 0 0 : ℤ) : ℂ) * X + C ((g 0 1 : ℤ) : ℂ), C ((g 1 0 : ℤ) : ℂ) * X + C ((g 1 1 : ℤ) : ℂ)]
      (p.homogenize w) := by
  rw [polySlash_apply, homogenize_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_mul, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  rfl
end GlobalTheory.HeckeFamilyMatrices.PerCoc
