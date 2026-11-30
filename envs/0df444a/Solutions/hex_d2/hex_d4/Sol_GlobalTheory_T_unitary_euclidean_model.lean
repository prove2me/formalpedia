-- Prove2me | solution 1 for GlobalTheory.T.unitary_euclidean_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:15:13.540726+00:00
-- url     : https://prove2.me/submissions/a202f067-719a-410a-934f-24f95dbbd074

import Mathlib
import Definitions.hex_6f.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryEuclideanModel
import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_21.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryEuclideanModelStatement
import Theorems.hex_24.hex_fb.Thm_GlobalTheory_CompanionTheory_RealCount_dualRep_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} (E : KMod n), ∃ (e : (E.V →L[ℂ] ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E.V))) (ρ' : Matrix.unitaryGroup (Fin n) ℂ →* (EuclideanSpace ℂ (Fin (Module.finrank ℂ E.V)) →L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E.V)))), Continuous ρ' ∧ (∀ k v, ‖ρ' k v‖ = ‖v‖) ∧ ∀ k ξ, e (ξ ∘L E.ρ k⁻¹) = ρ' k (e ξ) := by
  first | exact @GlobalTheory.CompanionTheory.RealCount.dualRep_exists | exact GlobalTheory.CompanionTheory.RealCount.dualRep_exists | (intros; apply GlobalTheory.CompanionTheory.RealCount.dualRep_exists <;> assumption)
end _root_.GlobalTheory.T
