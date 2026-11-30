-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.B5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:53:25.597129+00:00
-- url     : https://prove2.me/submissions/37ab479c-7f09-4402-afc7-dc39a7b57007

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_1e.hex_9d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kappa_commute_raising_constant
import Theorems.hex_31.hex_98.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_normal_form_upper_right
import Theorems.hex_f5.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_upper_sum_diagonal_zero
import Theorems.hex_ba.hex_11.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_diag_GxB
import Theorems.hex_52.hex_34.Thm_Formalism_FourierDecayAlt_P_Mx5_kappa_commute_raising_constant
import Theorems.hex_a4.hex_bb.Thm_Formalism_FourierDecayAlt_P_Mx7_kappa_commute_raising_constant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A)
variable {d}
namespace Formalism.FourierDecayAlt.P.NFx4.NO
theorem _root_.solution (hRel : d.Rel) (Y : ℂ) (ρ : M.Ty P) :
    Pj d ρ * d.QQ Y 0 1 * Pj d ρ = M.xC P ρ Y • (d.L.GG * d.L.m0 Y * Pj d ρ) := by
  rw [normal_form_upper_right, mul_add, add_mul, upper_sum_diagonal_zero hRel, add_zero, diag_GxB hRel Y ρ (fun f => kappa_commute_raising_constant hRel f Y)]
end Formalism.FourierDecayAlt.P.NFx4.NO
