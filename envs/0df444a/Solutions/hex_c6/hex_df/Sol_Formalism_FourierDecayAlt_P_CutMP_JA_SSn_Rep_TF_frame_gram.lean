-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF.frame_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:35:52.807609+00:00
-- url     : https://prove2.me/submissions/1959b452-5a58-4f33-a470-28261694328b

import Definitions.hex_84.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepCut
import Definitions.hex_b3.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFrameTwo
import Definitions.hex_a7.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_TC
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_33.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThtFacts
import Theorems.hex_2e.hex_a6.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_herm_swap
import Theorems.hex_20.hex_e7.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_eq_sum_herm_smul_frame_of_inW
import Theorems.hex_4b.hex_2c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_frame_inW
import Theorems.hex_ec.hex_3d.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_herm_sum_right
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_da.hex_7c.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_herm_sum_right
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_75.hex_c2.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_herm_swap
import Theorems.hex_f1.hex_6f.Thm_PI_PolynomialProperness_CoreW_herm_sum_right
import Theorems.hex_04.hex_f6.Thm_PI_PolynomialProperness_herm_sum_right
import Theorems.hex_71.hex_01.Thm_PI_StabPairsW_herm_swap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hT : 0 < Tz k r z)
    {F G : Fin k → Fin (2 * r + k + 1) → ℂ} (hF : Q.IsFrameOf k r [z] F) (hG : Q.IsFrameOf k r [z] G) (t u : Fin k) :
    ∑ q, herm (Hpk k r) (F q) (G t) * star (herm (Hpk k r) (F q) (G u)) = if u = t then 1 else 0 := by
  have e : ∑ q, herm (Hpk k r) (F q) (G t) * star (herm (Hpk k r) (F q) (G u)) =
      herm (Hpk k r) (G u) (∑ q, herm (Hpk k r) (G t) (F q) • F q) := by
    rw [herm_sum_right]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [herm_swap (F q) (G t), herm_swap (F q) (G u), star_star, mul_comm]
  rw [e, ← eq_sum_herm_smul_frame_of_inW hz hT hF (frame_inW hG t)]
  exact hG.2.1 u t
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
