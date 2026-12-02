-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBM.psi_conj_UW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:24:34.470887+00:00
-- url     : https://prove2.me/submissions/42f3ed28-b584-4f22-a94b-8f479be2063e

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Theorems.hex_f4.hex_28.Thm_Formalism_FourierDecayAlt_P_PBM_ell_conj_UW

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
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution {r : ℕ} (Z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) (E : B.Mat k r) (hE : E ∈ UWset k r Z)
    (g : B.Mat k r) : psi k r Z c (E⁻¹ * g * E) = psi k r Z c g := by
  unfold psi; rw [ell_conj_UW Z E hE]
end Formalism.FourierDecayAlt.P.PBM
