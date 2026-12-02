-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.embG_conj_mMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:04:57.301955+00:00
-- url     : https://prove2.me/submissions/e5f12c4c-a37f-4b98-8079-520064f30819

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Theorems.hex_6a.hex_8b.Thm_Formalism_FourierDecayAlt_P_PBM_embG_inv
import Theorems.hex_c4.hex_fe.Thm_Formalism_FourierDecayAlt_P_Ux4_embG_mul_mMap
import Theorems.hex_3c.hex_d0.Thm_Formalism_FourierDecayAlt_P_Ux4_mMap_mul_embG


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
theorem _root_.solution (y y' : B.Mat k ρ) (hy : IsUnit y.det) (Z : Matrix (Fin j) (Fin j) ℂ) (γ : B.Mat k ρ) :
    (U.embG k j ρ y)⁻¹ * U.mMap k j ρ Z γ * U.embG k j ρ y' = U.mMap k j ρ Z (y⁻¹ * γ * y') := by
  rw [embG_inv y hy, Ux4.embG_mul_mMap, Ux4.mMap_mul_embG]
end Formalism.FourierDecayAlt.P.PBM
