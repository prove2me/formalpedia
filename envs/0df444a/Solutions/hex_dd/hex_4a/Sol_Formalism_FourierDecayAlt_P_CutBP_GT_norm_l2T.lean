-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.GT.norm_l2T
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:57:49.841462+00:00
-- url     : https://prove2.me/submissions/86877971-7889-4e0b-b278-748c03541bf4

import Definitions.hex_74.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTop
import Definitions.hex_3d.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCore
import Definitions.hex_0c.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopB
import Theorems.hex_93.hex_fa.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_norm_l1T

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.GT
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.GermRateSplit Finset Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutBP.GT
theorem _root_.solution (m : ℕ) : ‖l2T m‖ = 1 := by
  rw [l2T, norm_mul, Complex.norm_I, norm_l1T, one_mul]
end Formalism.FourierDecayAlt.P.CutBP.GT
