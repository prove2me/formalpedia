-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_PBH_leviElement_inv__a04ab5391e84
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:18:21.234139+00:00
-- url     : https://prove2.me/submissions/5f27e7fd-08e9-446e-bcc0-1b40a8fc479a

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ec.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointStep
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Theorems.hex_33.hex_d1.Thm_P2M_Formalism_FourierDecayAlt_P_PBH_muP_one__5a284327ed9f
import Theorems.hex_0a.hex_cb.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_leviElement_mul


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
theorem _root_.solution {n : ℕ} (q : Matrix (Fin n) (Fin n) ℂ) (hq : IsUnit q.det) : (U.muP k n ρ q)⁻¹ = U.muP k n ρ q⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [leviElement_mul, Matrix.mul_nonsing_inv _ hq, muP_one']
end Formalism.FourierDecayAlt.P.PBH
