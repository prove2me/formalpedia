-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.germ_continuity_all_levels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:09:26.67021+00:00
-- url     : https://prove2.me/submissions/fe1d13cc-7dd0-4904-97fa-6a3d10a222fc

import Definitions.hex_2d.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermContinuity
import Definitions.hex_11.hex_93.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGInt
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Definitions.hex_80.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGSlice
import Definitions.hex_dc.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX_UwTop
import Definitions.hex_61.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimE
import Definitions.hex_f1.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermContinuityAllLevels
import Theorems.hex_24.hex_d6.Thm_Formalism_FourierDecayAlt_P_CutBP_rank_below_compact
import Theorems.hex_55.hex_76.Thm_Formalism_FourierDecayAlt_P_CutBP_germContAll_of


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
open scoped ComplexConjugate ENNReal
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution : GermContAll := germContAll_of rank_below_compact
end Formalism.FourierDecayAlt.P.CutBP
