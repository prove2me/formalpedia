-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeBound.schur_zero_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:53:27.517983+00:00
-- url     : https://prove2.me/submissions/f21ec3ca-f58f-413f-9546-52cbefca2d65

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_30.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumRangeEsymmLMulSchur
import Theorems.hex_61.hex_e7.Thm_GroundTheory_Automorphic_Spherical_altQuot_eq_of_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.SatakeBound
theorem _root_.solution : schur (0 : Fin n → ℤ) = 1 :=
  altQuot_eq_of_mul (by rw [mul_one, zero_add]; rfl)
end GlobalTheory.CompanionTheory.SatakeBound
