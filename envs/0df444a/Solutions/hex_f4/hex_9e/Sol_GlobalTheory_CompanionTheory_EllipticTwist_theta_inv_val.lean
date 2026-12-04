-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EllipticTwist.theta_inv_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:17:53.581319+00:00
-- url     : https://prove2.me/submissions/491a2f76-2a7d-4e28-a50f-53cd68e58293

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_cb.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEigenbasis
import Theorems.hex_1c.hex_ba.Thm_GlobalTheory_CompanionTheory_EllipticTwist_theta_val
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.Tf.Loc (twConj)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EllipticTwist
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.EllipticTwist
theorem _root_.solution (g : GL (Fin n) ℂ) :
    ((thetaR (starRingEnd ℂ) n g)⁻¹).val = g.valᴴ := by
  rw [← map_inv, theta_val, inv_inv]
end GlobalTheory.CompanionTheory.EllipticTwist
