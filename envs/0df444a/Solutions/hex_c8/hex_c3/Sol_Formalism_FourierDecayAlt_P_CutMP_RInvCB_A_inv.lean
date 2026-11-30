-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.RInvCB.A_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:37:28.292677+00:00
-- url     : https://prove2.me/submissions/032a5ad2-0a59-4957-bc15-72cf3b028cb4

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_89.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_DetTransposeApply
import Definitions.hex_eb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCB
import Theorems.hex_1a.hex_a2.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_uh_isUnit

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
open Matrix
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.RInvCB
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.RInvCB
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {h m : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hh : h ∈ UWset k r z) (hm : m ∈ Nset k r) : (h⁻¹ * m⁻¹)⁻¹ = m * h := by
  rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ (uh_isUnit hm.1),
    Matrix.nonsing_inv_nonsing_inv _ (uh_isUnit hh.1)]
end Formalism.FourierDecayAlt.P.CutMP.RInvCB
