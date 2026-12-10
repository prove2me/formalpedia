-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.clozelCohomological_of_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T11:18:51.723721+00:00
-- url     : https://prove2.me/submissions/1838371f-5c98-4015-8da8-c9d851c42bb6

import Definitions.hex_ee.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ClozelCohomologicalOfRest
import Definitions.hex_d9.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_KTypeHolds
import Definitions.hex_1e.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_KugaAbsoluteValues_KugaAbsHolds
import Definitions.hex_e0.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_UnitaryCurves_StarMulOfPlaces
import Definitions.hex_f8.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CasimirBounds_CasBoundHolds
import Definitions.hex_c5.hex_bd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CoefficientGluing_CoefGlueHolds
import Definitions.hex_5f.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ClozelCohomologicalOfThree
import Theorems.hex_dc.hex_f0.Thm_PositivityTheory_Rg_Cz_GK_gkData_holds
import Theorems.hex_1f.hex_34.Thm_PositivityTheory_Rg_Cz_casBound_holds
import Theorems.hex_c4.hex_28.Thm_PositivityTheory_Rg_Cz_clozelCohomological_of_rest
import Theorems.hex_e3.hex_f0.Thm_PositivityTheory_Rg_Cz_coefGlue_holds
import Theorems.hex_d7.hex_56.Thm_PositivityTheory_Rg_Cz_kType_holds
import Theorems.hex_cc.hex_e5.Thm_PositivityTheory_Rg_Cz_kugaAbs_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
namespace PositivityTheory.Rg.Cz
theorem _root_.solution (hw : WhitLie) (hkg : KugaGlue) (hco : Cochain) : GlobalTheory.Published.ClozelCohomological :=
  clozelCohomological_of_rest kType_holds GK.gkData_holds hw kugaAbs_holds hkg coefGlue_holds hco casBound_holds
end PositivityTheory.Rg.Cz
