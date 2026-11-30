-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.jDRGrp_of_halves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:19:50.270972+00:00
-- url     : https://prove2.me/submissions/795f114a-4c90-47d3-90f1-373466b4a118

import Definitions.hex_45.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatOpA
import Definitions.hex_4e.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGTrChain
import Definitions.hex_7a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGQLFam
import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGVTr
import Definitions.hex_9b.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGVsTr
import Definitions.hex_f0.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapR
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top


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
theorem _root_.solution (hP : JDRGrpP) (hM : JDRGrpM) : JDRGrp := by
  intro Cc E _ _ _ Wp Wq _ _ _ _ _ _ S T f χ ν' m₀ top A₀ hB v y
  obtain ⟨Θ, h1, h3, hR⟩ := hP Cc E Wp Wq S T f χ ν' m₀ top A₀ hB v y
  obtain ⟨Θv, h2, h4, hRv⟩ := hM Cc E Wp Wq S T f χ ν' m₀ top A₀ hB v y
  exact ⟨Θ, Θv, h1, h2, h3, h4, fun J hJ c hc g hg hcg => ⟨hR J hJ c hc g hg hcg, hRv J hJ c hc g hg hcg⟩⟩
end Formalism.FourierDecayAlt.P.CutMP
