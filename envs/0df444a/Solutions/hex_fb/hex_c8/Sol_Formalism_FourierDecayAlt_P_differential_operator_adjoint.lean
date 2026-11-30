-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.differential_operator_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:09:49.103699+00:00
-- url     : https://prove2.me/submissions/00bfc05b-9c79-4497-bb5d-820f3db60813

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_ba.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftDerivativeCurves
import Definitions.hex_b3.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameEntries
import Definitions.hex_db.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieBracketMultiplication
import Theorems.hex_4d.hex_c6.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_uw_mul
import Theorems.hex_27.hex_c2.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_uw_inv
import Theorems.hex_16.hex_d2.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_lie_conj
import Theorems.hex_6d.hex_c7.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_lie_conj
import Theorems.hex_0d.hex_14.Thm_Formalism_FourierDecayAlt_P_QrD_dOp_hasDeriv
import Theorems.hex_e2.hex_9e.Thm_Formalism_FourierDecayAlt_P_QrD_exp_uw
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_13.hex_4b.Thm_Formalism_FourierDecayAlt_P_Qx8_exp_conj_uh
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_82.hex_f3.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.Qr.DOpAd := by
  intro W _ _ _ k r z π hπ X hX h hh
  have hi := LieBracketMultiplication.uw_inv hh
  refine ⟨hi, LieBracketMultiplication.lie_conj hX hh, ?_⟩
  have hd := dOp_hasDeriv hπ.1 hπ.2 hX
  let L : (W →L[ℂ] W) →L[ℂ] (W →L[ℂ] W) :=
    (ContinuousLinearMap.compL ℂ W W W (π h)).comp ((ContinuousLinearMap.compL ℂ W W W).flip (π h⁻¹))
  have h2 := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have h3 : (fun t : ℝ => π (NormedSpace.exp ((t : ℂ) • (h * X * h⁻¹)))) =
      (L.restrictScalars ℝ) ∘ fun t : ℝ => π (NormedSpace.exp ((t : ℂ) • X)) := by
    funext t
    rw [Qx8.exp_conj_uh hh.1, Matrix.mul_assoc, hπ.1.2 _ hh _ (LieBracketMultiplication.uw_mul (exp_uw hX t) hi),
      hπ.1.2 _ (exp_uw hX t) _ hi]
    rfl
  unfold dOp
  rw [h3]
  exact h2.deriv
end Formalism.FourierDecayAlt.P
