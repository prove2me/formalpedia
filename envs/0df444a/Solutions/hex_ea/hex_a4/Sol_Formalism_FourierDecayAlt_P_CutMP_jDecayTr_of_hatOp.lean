-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.jDecayTr_of_hatOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:17:37.362221+00:00
-- url     : https://prove2.me/submissions/ffc9452d-bad7-4045-a36b-ecae45441e1c

import Definitions.hex_6c.hex_a4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDRed
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_70.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDJDJComm
import Definitions.hex_59.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDQQ
import Theorems.hex_a8.hex_e0.Thm_Formalism_FourierDecayAlt_P_CutMP_jDecayTr_of_open
import Theorems.hex_ae.hex_60.Thm_Formalism_FourierDecayAlt_P_CutMP_transfer_commutation_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open NumberField
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution (h2 : JDHatOp) : JDecayTr := jDecayTr_of_open h2 transfer_commutation_holds
end Formalism.FourierDecayAlt.P.CutMP
