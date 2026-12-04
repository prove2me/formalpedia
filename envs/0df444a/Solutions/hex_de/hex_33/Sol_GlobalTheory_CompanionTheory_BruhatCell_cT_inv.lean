-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BruhatCell.cT_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:39:42.976578+00:00
-- url     : https://prove2.me/submissions/4d2a2335-64c7-4232-9409-5a6267d949fa

import Mathlib
import Definitions.hex_46.hex_da.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_EisCellsDefs
import Definitions.hex_9d.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBlockMatrixTwoByTwoFinEq
import Theorems.hex_32.hex_42.Thm_GlobalTheory_CompanionTheory_BruhatCell_cT_mul
import Theorems.hex_02.hex_a1.Thm_GlobalTheory_CompanionTheory_BruhatCell_cT_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions.EC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BruhatCell
variable {K : Type} [Field K]
variable (σ : K →+* K)
namespace GlobalTheory.CompanionTheory.BruhatCell
theorem _root_.solution {a : ℕ} {x : Matrix (Fin a) (Fin a) K} (hx : IsUnit x.det) : cT σ x⁻¹ = (cT σ x)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← cT_mul, Matrix.mul_nonsing_inv _ hx, cT_one]
end GlobalTheory.CompanionTheory.BruhatCell
