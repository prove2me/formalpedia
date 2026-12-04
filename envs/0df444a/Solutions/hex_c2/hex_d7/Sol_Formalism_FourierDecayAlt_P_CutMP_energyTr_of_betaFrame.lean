-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.energyTr_of_betaFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:42:05.74143+00:00
-- url     : https://prove2.me/submissions/62e0f842-2b2a-4666-a405-d4be080395e7

import Definitions.hex_8b.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnAsm
import Definitions.hex_a7.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnFoldRev
import Definitions.hex_52.hex_83.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnAdmLen
import Definitions.hex_38.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnBesselFold
import Definitions.hex_bb.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnCVInCC
import Definitions.hex_79.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L2BoundAtBuiltPlaceHolds
import Definitions.hex_10.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnBetaFrame
import Definitions.hex_2c.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnergyTr
import Theorems.hex_00.hex_53.Thm_Formalism_FourierDecayAlt_P_CutMP_En_bessel_folding_at_built_place
import Theorems.hex_5f.hex_98.Thm_Formalism_FourierDecayAlt_P_CutMP_En_L2_bound_at_built_place_holds
import Theorems.hex_f7.hex_cb.Thm_Formalism_FourierDecayAlt_P_CutMP_En_admissible_length_holds
import Theorems.hex_59.hex_4a.Thm_Formalism_FourierDecayAlt_P_CutMP_En_energyTr_of_parts
import Theorems.hex_1c.hex_2b.Thm_Formalism_FourierDecayAlt_P_CutMP_En_folding_reversal_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution (h : En.BetaFrame) : EnergyTr :=
  En.energyTr_of_parts En.folding_reversal_holds En.admissible_length_holds En.bessel_folding_at_built_place En.L2_bound_at_built_place_holds h
end Formalism.FourierDecayAlt.P.CutMP
