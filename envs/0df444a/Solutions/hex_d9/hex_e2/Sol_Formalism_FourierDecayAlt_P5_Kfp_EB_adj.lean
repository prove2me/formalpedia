-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.Kfp.EB_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:25:22.380261+00:00
-- url     : https://prove2.me/submissions/45b1b83e-17e0-4ec6-a5e0-62fe0bf7b224

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_01.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticFormTwoTwo_RadialDecompositionOfParts
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_38.hex_ce.Def_Formalism_HermitianCurvature_TopDensNonnegOfKappa
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Theorems.hex_0b.hex_ff.Thm_Formalism_FourierDecayAlt_P5_Kfp_dOp_skew
import Theorems.hex_f4.hex_73.Thm_Formalism_FourierDecayAlt_P_QrD_frame_lie
import Theorems.hex_8f.hex_45.Thm_Formalism_FourierDecayAlt_P_Qx8_hpart1_unitB
import Theorems.hex_bc.hex_97.Thm_Formalism_FourierDecayAlt_P_Qx8_hpart2_unitB
import Theorems.hex_01.hex_0f.Thm_Formalism_FourierDecayAlt_P_differential_operator_linear


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.Kfp
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {z : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (W →L[ℂ] W)}
namespace Formalism.FourierDecayAlt.P5.Kfp
theorem _root_.solution (hπ : IsCRepOn (UWset k r z) π) (hc : ContinuousOn π (UWset k r z))
    (hu : ∀ h ∈ UWset k r z, ∀ v, ‖π h v‖ = ‖v‖) {m : ℕ} {Bs : Fin m → Fin (2 * r + k + 1) → ℂ}
    (hB : IsFrameOf k r [z] Bs) (a b : Fin m) (v w : W) :
    ⟪EB π Bs a b v, w⟫_ℂ = ⟪v, EB π Bs b a w⟫_ℂ := by
  obtain ⟨l1, l2⟩ := frame_lie hB a b
  have hR : IsRepW k r z π := ⟨hπ, hc⟩
  have e1 : hpart1 (Hpk k r) (unitB (Hpk k r) Bs b a) =
      (((-1 : ℝ) : ℂ)) • hpart1 (Hpk k r) (unitB (Hpk k r) Bs a b) := by
    rw [Qx8.hpart1_unitB, Qx8.hpart1_unitB]
    push_cast
    module
  have e2 : hpart2 (Hpk k r) (unitB (Hpk k r) Bs b a) = hpart2 (Hpk k r) (unitB (Hpk k r) Bs a b) := by
    rw [Qx8.hpart2_unitB, Qx8.hpart2_unitB, add_comm (unitB (Hpk k r) Bs b a)]
  have hlin := (differential_operator_linear W k r z π hR _ _ l1 l1).2 (-1)
  show ⟪ecOp π (unitB (Hpk k r) Bs a b) v, w⟫_ℂ = ⟪v, ecOp π (unitB (Hpk k r) Bs b a) w⟫_ℂ
  unfold ecOp
  rw [e1, e2, hlin]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, dOp_skew hπ hc hu l1, dOp_skew hπ hc hu l2]
  simp only [Complex.conj_I, neg_smul, one_smul, ContinuousLinearMap.neg_apply, inner_neg_right]
  ring
end Formalism.FourierDecayAlt.P5.Kfp
