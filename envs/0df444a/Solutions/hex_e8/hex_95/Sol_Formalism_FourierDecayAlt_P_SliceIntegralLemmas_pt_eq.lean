-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SliceIntegralLemmas.pt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:22:21.22351+00:00
-- url     : https://prove2.me/submissions/2cd5b544-05a6-4473-993f-ea4cb836d051

import Definitions.hex_84.hex_5c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceIntegralJacobianFactor
import Definitions.hex_e3.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHB2
import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_df.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowVLift
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Definitions.hex_04.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AsmCastMCastM
import Definitions.hex_fa.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Tower
import Definitions.hex_f3.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VLetZeroNear
import Definitions.hex_54.hex_ef.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniOfCore
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_ad.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProperLeftVariablesDomain
import Theorems.hex_75.hex_98.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_mMap_castM
import Theorems.hex_a8.hex_ad.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M2
import Theorems.hex_f7.hex_6c.Thm_Formalism_FourierDecayAlt_P_PBH_M2
import Theorems.hex_83.hex_29.Thm_Formalism_FourierDecayAlt_P_PBH_asm_castM_castM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SliceIntegralLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.LeftFubiniLemmas
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.SliceIntegralLemmas
theorem _root_.solution {k r j : ℕ} (hj : j + 1 ≤ r) (Z : Matrix (Fin j) (Fin j) ℂ) (hZ : IsUnit Z.det) (τ : ℂ) (hτ : τ ≠ 0)
    (γ : B.Mat k (r - (j + 1))) (e0 : j + (r - j) = r) (h1 : 1 + (r - (j + 1)) = r - j) :
    D.castM e0 (U.mMap k j (r - j) Z (D.castM h1 (U.mMap k 1 (r - (j + 1)) (Matrix.of fun _ _ => τ) γ))) =
      LevelPointCoordinates.x0 k r j hj Z τ γ := by
  rw [mMap_castM, Formalism.FourierDecayAlt.P.PBH.asm_castM_castM]
  unfold LevelPointCoordinates.x0 LevelPointCoordinates.zfull
  have hM : D.castM (Formalism.FourierDecayAlt.P.PBH.hs' k j (r - (j + 1)))
      (U.mMap k j (1 + (r - (j + 1))) Z (U.mMap k 1 (r - (j + 1)) (Matrix.of fun _ _ => τ) γ)) =
      U.mMap k (j + 1) (r - (j + 1)) (U.blk2 Z 0 0 (Matrix.of fun _ _ => τ)) γ :=
    Formalism.FourierDecayAlt.P.PBH.M2 (k := k) (ρ := r - (j + 1)) Z hZ τ hτ γ
  rw [← hM, Formalism.FourierDecayAlt.P.PBH.asm_castM_castM]
end Formalism.FourierDecayAlt.P.SliceIntegralLemmas
