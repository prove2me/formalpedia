-- Prove2me | solution 1 for GlobalTheory.BigOn.exportSt_of_reading_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:30:55.715092+00:00
-- url     : https://prove2.me/submissions/b126c688-0e94-464b-82eb-5e9844fd2465

import Definitions.hex_b0.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExportFromReciprocityTheorems
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_c3.hex_24.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ExportSt
import Definitions.hex_7a.hex_c2.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ExportStOfPrintsStatement
import Definitions.hex_89.hex_e5.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ExportStOfReading
import Theorems.hex_43.hex_02.Thm_GlobalTheory_T_exportSt_of_discrete_series_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp
open GlobalTheory GlobalTheory.BigOn
namespace GlobalTheory.BigOn
theorem _root_.solution :
    GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.GlobalArtinReciprocity → GlobalTheory.Published.RayClassFieldSt →
      GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.CasselmanWallach →
      GlobalTheory.SerStd.SeriesRatS → _root_.GlobalTheory.BigOn.ExportedStatement :=
  _root_.GlobalTheory.T.exportSt_of_discrete_series_cover
end GlobalTheory.BigOn
