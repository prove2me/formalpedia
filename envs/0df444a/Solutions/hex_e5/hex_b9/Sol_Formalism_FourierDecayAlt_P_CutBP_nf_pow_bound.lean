-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.nf_pow_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:35:20.160612+00:00
-- url     : https://prove2.me/submissions/35db0941-3aad-4f76-a24f-c1a7cd54f55e

import Definitions.hex_1b.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDom
import Definitions.hex_4b.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDomCutInt
import Definitions.hex_03.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLemB
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_5d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDCCLower
import Definitions.hex_f1.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2OperatorBoundHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (y : ℝ) (hy : 0 ≤ y) (a b : ℕ) (E : ℝ) (hE : 0 ≤ E) : y ^ (a - b) * E ≤ E + y ^ a * E := by
  have hya : 0 ≤ y ^ a * E := mul_nonneg (pow_nonneg hy _) hE
  rcases le_total y 1 with h | h
  · have h1 : y ^ (a - b) ≤ 1 := pow_le_one₀ hy h
    nlinarith [mul_le_mul_of_nonneg_right h1 hE]
  · have h1 : y ^ (a - b) ≤ y ^ a := pow_le_pow_right₀ h (Nat.sub_le a b)
    nlinarith [mul_le_mul_of_nonneg_right h1 hE]
end Formalism.FourierDecayAlt.P.CutBP
