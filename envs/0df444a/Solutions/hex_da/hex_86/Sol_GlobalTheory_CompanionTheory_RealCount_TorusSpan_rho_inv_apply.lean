-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.TorusSpan.rho_inv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:23:57.759725+00:00
-- url     : https://prove2.me/submissions/950ca5e4-69ea-45e7-9c4e-90e8f6cc40db

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_84.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CPoly
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Definitions.hex_5f.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWeightSpacesSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.TorusSpan
open PositivityTheory.RgBcC Module.End
variable {n : ℕ}
variable (E : KMod n)
namespace GlobalTheory.CompanionTheory.RealCount.TorusSpan
theorem _root_.solution (k : Matrix.unitaryGroup (Fin n) ℂ) (y : E.V) : E.ρ k (E.ρ k⁻¹ y) = y := by
  rw [← ContinuousLinearMap.mul_apply, ← map_mul, mul_inv_cancel, map_one, ContinuousLinearMap.one_apply]
end GlobalTheory.CompanionTheory.RealCount.TorusSpan
