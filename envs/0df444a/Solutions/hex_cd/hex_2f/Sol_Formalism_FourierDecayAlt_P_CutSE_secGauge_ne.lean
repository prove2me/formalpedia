-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.secGauge_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:21:08.687683+00:00
-- url     : https://prove2.me/submissions/69d67abb-1359-47e1-9d09-c915f2ecadb6

import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Definitions.hex_5a.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDResRad
import Definitions.hex_74.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASecFinal
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_8a.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSSection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution {c : Fin r → ℂ} (hc : c ∈ OmX r) : secGauge k r c ≠ 0 := by
  unfold secGauge
  refine Finset.prod_ne_zero_iff.mpr (fun a _ => ?_)
  exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr (hc a)))
end Formalism.FourierDecayAlt.P.CutSE
