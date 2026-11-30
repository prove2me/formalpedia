-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.B3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:37:36.414454+00:00
-- url     : https://prove2.me/submissions/d19eab6d-b4e7-4329-9ca1-4aeb808e4749

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_1a.hex_7c.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kappa_commute_l0
import Theorems.hex_9c.hex_0f.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_normal_form_lower_left
import Theorems.hex_5a.hex_d9.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_lower_sum_diagonal_zero
import Theorems.hex_ba.hex_11.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_diag_GxB
import Theorems.hex_45.hex_77.Thm_Formalism_FourierDecayAlt_P_Mx5_kappa_commute_l0
import Theorems.hex_4a.hex_3b.Thm_Formalism_FourierDecayAlt_P_Mx7_kappa_commute_l0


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
    Pj d ρ * d.QQ Y 1 0 * Pj d ρ = M.xC P ρ Y • (d.L.GG * d.L.l0 Y * Pj d ρ) := by
  rw [normal_form_lower_left, mul_add, add_mul, lower_sum_diagonal_zero hRel, add_zero, diag_GxB hRel Y ρ (fun f => kappa_commute_l0 hRel f Y)]
end Formalism.FourierDecayAlt.P.NFx4.NO
