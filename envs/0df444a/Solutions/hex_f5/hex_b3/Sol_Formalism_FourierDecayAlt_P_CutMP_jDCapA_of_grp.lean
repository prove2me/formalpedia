-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.jDCapA_of_grp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:55:57.362706+00:00
-- url     : https://prove2.me/submissions/6033fad2-dd48-4622-834e-b50c5787c4fb

import Definitions.hex_a8.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapA
import Definitions.hex_be.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRModelV
import Definitions.hex_b1.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRDrTr
import Definitions.hex_e4.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAVTr
import Theorems.hex_3c.hex_8b.Thm_Formalism_FourierDecayAlt_P_CutMP_capelli_transition_holds
import Theorems.hex_2f.hex_eb.Thm_Formalism_FourierDecayAlt_P_CutMP_jDCapA_of_parts
import Theorems.hex_9c.hex_e0.Thm_Formalism_FourierDecayAlt_P_CutMP_residue_derivative_transition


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
open Gauge Gauge.VLem
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution (hG : JDAGrp) : JDCapA := jDCapA_of_parts hG capelli_transition_holds residue_derivative_transition
end Formalism.FourierDecayAlt.P.CutMP
