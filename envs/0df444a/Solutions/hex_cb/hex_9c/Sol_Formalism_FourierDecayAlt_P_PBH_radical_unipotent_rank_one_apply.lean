-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.radical_unipotent_rank_one_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:56:09.032081+00:00
-- url     : https://prove2.me/submissions/77c281d9-5f8f-4972-b789-d844f0db1781

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ec.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointStep
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Theorems.hex_d4.hex_12.Thm_Formalism_FourierDecayAlt_P_Ux2_block3_apply
import Theorems.hex_1c.hex_ef.Thm_Formalism_FourierDecayAlt_P_Ux3_block3_apply
import Theorems.hex_70.hex_71.Thm_Formalism_FourierDecayAlt_P_Ux3_rn_eq
import Theorems.hex_b9.hex_27.Thm_Formalism_FourierDecayAlt_P_Ux4_block3_apply
import Theorems.hex_cf.hex_90.Thm_Formalism_FourierDecayAlt_P_Ux6_block3_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}
open Dx2.Split
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution (y : U.RC k 1 ρ) (p q : U.Ix k 1 ρ) :
    U.Rn k 1 ρ y (U.eB k 1 ρ p) (U.eB k 1 ρ q) =
      Matrix.fromBlocks (Matrix.fromBlocks 1 (-(G.wMat 1 * (Matrix.of y.1)ᴴ * Hpk k ρ)) 0 1)
        (Matrix.fromRows (G.wMat 1 * ((-(1 / 2 : ℂ)) • ((Matrix.of y.1)ᴴ * Hpk k ρ * Matrix.of y.1) + U.skewOf y.2))
          (Matrix.of y.1)) (Matrix.fromCols 0 0) 1 p q := by
  rw [Ux3.rn_eq, Ux3.block3_apply]
end Formalism.FourierDecayAlt.P.PBH
