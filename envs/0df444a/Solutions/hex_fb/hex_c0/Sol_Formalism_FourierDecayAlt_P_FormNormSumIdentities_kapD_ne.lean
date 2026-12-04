-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.FormNormSumIdentities.kapD_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:19:21.49525+00:00
-- url     : https://prove2.me/submissions/97bf26cb-f7fb-49e1-bd0f-b8240c523601

import Definitions.hex_1f.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizePtG
import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_6f.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSumLeOfForm
import Definitions.hex_49.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateSplit
import Definitions.hex_e6.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbGermRateLowBOfParts
import Theorems.hex_91.hex_9b.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_fs_one_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.FormNormSumIdentities
theorem _root_.solution (r : ℕ) {g : ℝ} (hg : 0 < g) (b s : ℕ) : kapD r g b s ≠ 0 :=
  mul_ne_zero (fs_one_ne r hg _ _) (pow_ne_zero _ (fs_one_ne r hg _ _))
end Formalism.FourierDecayAlt.P.FormNormSumIdentities
