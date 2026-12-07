-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfInt.euler_constant_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:54.585875+00:00
-- url     : https://prove2.me/submissions/45d3b8ce-045d-4ca5-96d5-4fcac0035e51

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_d3.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharpolyFactorCoeffZeroValuationEqProd
import Theorems.hex_8b.hex_76.Thm_GlobalTheory_CompanionTheory_HalfInt_r0_pos
import Theorems.hex_b0.hex_79.Thm_GlobalTheory_CompanionTheory_HalfInt_euler_radius_lt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open scoped NumberTheorySymbols
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfInt
variable {M : ℕ}
namespace GlobalTheory.CompanionTheory.HalfInt
theorem _root_.solution : 1 ≤ K0 := by
  have h1 := r0_pos
  have h2 := euler_radius_lt_one
  unfold K0
  rw [le_div_iff₀ (by nlinarith)]
  nlinarith
end GlobalTheory.CompanionTheory.HalfInt
