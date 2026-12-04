-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.modelPlaceBuilt2_of_openQQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:45:07.443424+00:00
-- url     : https://prove2.me/submissions/6646839b-f008-4e48-88bb-39322de5cbe3

import Definitions.hex_d2.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDGaugeQQCore
import Definitions.hex_e3.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutAsm
import Definitions.hex_37.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLam
import Definitions.hex_f8.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutAdm
import Definitions.hex_f2.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBesselEigen
import Definitions.hex_4e.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCutTr
import Definitions.hex_f8.hex_98.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDGaugeQQAsm
import Theorems.hex_0b.hex_e0.Thm_Formalism_FourierDecayAlt_P_CutMP_modelPlaceBuilt3_of_openGC
import Theorems.hex_ad.hex_c2.Thm_Formalism_FourierDecayAlt_P_CutMP_modelPlaceBuilt2_of_3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open NumberField
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution (hJ : JfSmoothDS) (hK : Gauge.GCore) (h7 : EnergyTr) (h9 : EnergyReal)
    (h10 : JDecayTrQQ) (h11 : JAdjTrQQ) : JCT.ModelPlaceBuilt2 :=
  modelPlaceBuilt2_of_3 hJ (modelPlaceBuilt3_of_openGC hK h7 h9 h10 h11)
end Formalism.FourierDecayAlt.P.CutMP
