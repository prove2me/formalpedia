-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.HkC.polySlash_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:11:08.965986+00:00
-- url     : https://prove2.me/submissions/26de8cf6-3894-40ff-9e9b-af4926cbf90d

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_44.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorOnCocycleMapsCocycleCoboundaryConj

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
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.HkC
namespace GlobalTheory.HeckeFamilyMatrices.HkC
theorem _root_.solution (w : ℕ) (g : Matrix (Fin 2) (Fin 2) ℤ) (p : ℂ[X]) :
    slP w g p = ∑ i ∈ Finset.range (w + 1), C (p.coeff i) * (lA g ^ i * lB g ^ (w - i)) := by
  rw [slP, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.comp_apply, lcoeff_apply, LinearMap.toSpanSingleton_apply, ← C_mul']
  rfl
end GlobalTheory.HeckeFamilyMatrices.HkC
