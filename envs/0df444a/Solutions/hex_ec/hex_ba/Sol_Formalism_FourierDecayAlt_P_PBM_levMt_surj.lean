-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.levMt_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:21:09.024848+00:00
-- url     : https://prove2.me/submissions/37df4b4a-9ee5-448d-9b76-308ff6a342d1

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Theorems.hex_ca.hex_fd.Thm_Formalism_FourierDecayAlt_P_PBM_uw_block
import Theorems.hex_84.hex_7e.Thm_Formalism_FourierDecayAlt_P_PBM_uw_mid
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_94.hex_62.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_block


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
open Formalism.FourierDecayAlt.P.Dx2.Tower
variable {k : ℕ}
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution {r : ℕ} (o ρ : ℕ) (h : o + ρ = r) (z : Fin (2 * ρ + k + 1) → ℂ) (G : B.Mat k r)
    (hG : G ∈ UWset k r (D.castV h (liftVec k o ρ z))) :
    ∃ y : B.Mat k ρ, y ∈ UWset k ρ z ∧ D.castM h (ιLev k o ρ y) = G := by
  subst h
  rw [castV_rfl] at hG
  exact ⟨midB o ρ G, uw_mid o ρ z G hG, by rw [Formalism.FourierDecayAlt.P.Dx2.MN.castM_rfl, uw_block o ρ z G hG]⟩
end Formalism.FourierDecayAlt.P.PBM
