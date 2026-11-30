-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.opL_consC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:41:44.846845+00:00
-- url     : https://prove2.me/submissions/3ea22d5a-83a4-46d7-85dd-34f71343e7ea

import Definitions.hex_84.hex_55.Def_Formalism_HermitianCurvature_StatementHeads
import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_9f.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftVectorZeroBlock
import Theorems.hex_fc.hex_07.Thm_Formalism_FourierDecayAlt_P_PBH_fderiv_consC
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_60.hex_93.Thm_Formalism_FourierDecayAlt_P_Mx7_shS
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ}
variable {Wp Wq : Type*} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {t : ℂ} (ht : t ≠ 0)
    (f : (Fin (1 + ρ) → ℂ) → E) (c : Fin ρ → ℂ) (hf : consC t c ∈ OmX (1 + ρ) → DifferentiableAt ℝ f (consC t c))
    (l : Fin ρ) (i : Fin 6) :
    opL l i (fun c' => f (consC t c')) c = opL (shS l) i f (consC t c) := by
  fin_cases i
  · show pOp l (fun c' => f (consC t c')) c = pOp (shS l) f (consC t c)
    unfold pOp
    by_cases hc : c ∈ OmX ρ
    · have hc' := (omX_consC ht c).2 hc
      rw [if_pos hc, if_pos hc', consC_sh]
      unfold wirt
      rw [fderiv_consC t f c (hf hc'), fderiv_consC t f c (hf hc')]
    · rw [if_neg hc, if_neg (fun h => hc ((omX_consC ht c).1 h))]
  · show cOp l (fun c' => f (consC t c')) c = cOp (shS l) f (consC t c)
    simp only [cOp, consC_sh]
  · show ciOp l (fun c' => f (consC t c')) c = ciOp (shS l) f (consC t c)
    simp only [ciOp, consC_sh]
  · show pbOp l (fun c' => f (consC t c')) c = pbOp (shS l) f (consC t c)
    unfold pbOp
    by_cases hc : c ∈ OmX ρ
    · have hc' := (omX_consC ht c).2 hc
      rw [if_pos hc, if_pos hc', consC_sh]
      unfold wirtBar
      rw [fderiv_consC t f c (hf hc'), fderiv_consC t f c (hf hc')]
    · rw [if_neg hc, if_neg (fun h => hc ((omX_consC ht c).1 h))]
  · show cbOp l (fun c' => f (consC t c')) c = cbOp (shS l) f (consC t c)
    simp only [cbOp, consC_sh]
  · show cbiOp l (fun c' => f (consC t c')) c = cbiOp (shS l) f (consC t c)
    simp only [cbiOp, consC_sh]
end Formalism.FourierDecayAlt.P.PBH
