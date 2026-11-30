-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.lemma_b_from_xi_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T19:46:26.152282+00:00
-- url     : https://prove2.me/submissions/73766134-75cb-4822-a628-f675c9e37a99

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_e7.hex_d4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaBOfComponents
import Definitions.hex_e4.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselScaling
import Theorems.hex_ef.hex_cb.Thm_Formalism_FourierDecayAlt_P_BesselScaling_anyFromNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.B2.LemmaBFromXiFromParts := by
  intro hC hJ hD hI hB hX
  have hN : LemmaBNorm := by
    intro k r Wp Wq _ _ _ _ _ _ D A hA hF
    exact hC hX k r Wp Wq D A hA hF (hJ k r Wp Wq D) (hD k r Wp Wq D) (hI k r Wp Wq D A hA)
  exact ⟨hN, Formalism.FourierDecayAlt.P.BesselScaling.anyFromNorm hN hB⟩
end Formalism.FourierDecayAlt.P
