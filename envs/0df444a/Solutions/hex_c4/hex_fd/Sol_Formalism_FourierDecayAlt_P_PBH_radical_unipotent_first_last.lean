-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.radical_unipotent_first_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:59:57.502712+00:00
-- url     : https://prove2.me/submissions/1e164af1-4c26-4cd1-9f0f-16d8aa47b6b6

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ec.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointStep
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Theorems.hex_cb.hex_9c.Thm_Formalism_FourierDecayAlt_P_PBH_radical_unipotent_rank_one_apply
import Theorems.hex_b1.hex_14.Thm_Formalism_FourierDecayAlt_P_PBH_yHy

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
theorem _root_.solution (y : U.RC k 1 ρ) :
    U.Rn k 1 ρ y (U.eB k 1 ρ (Sum.inl (Sum.inl 0))) (U.eB k 1 ρ (Sum.inr 0)) =
      -(1 / 2 : ℂ) * nn y + Complex.I * (dy y : ℂ) := by
  rw [radical_unipotent_rank_one_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromRows_apply_inl, yHy]
end Formalism.FourierDecayAlt.P.PBH
