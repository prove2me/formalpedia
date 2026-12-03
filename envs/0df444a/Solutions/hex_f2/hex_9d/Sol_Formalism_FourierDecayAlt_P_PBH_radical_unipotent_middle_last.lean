-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.radical_unipotent_middle_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:03:01.227151+00:00
-- url     : https://prove2.me/submissions/677f1d8c-429a-427f-8d7f-7fa1204b2596

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ec.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointStep
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Theorems.hex_cb.hex_9c.Thm_Formalism_FourierDecayAlt_P_PBH_radical_unipotent_rank_one_apply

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
theorem _root_.solution (y : U.RC k 1 ρ) (v : Fin (2 * ρ + k + 1)) :
    U.Rn k 1 ρ y (U.eB k 1 ρ (Sum.inl (Sum.inr v))) (U.eB k 1 ρ (Sum.inr 0)) = cy y v := by
  rw [radical_unipotent_rank_one_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromRows_apply_inr]; rfl
end Formalism.FourierDecayAlt.P.PBH
