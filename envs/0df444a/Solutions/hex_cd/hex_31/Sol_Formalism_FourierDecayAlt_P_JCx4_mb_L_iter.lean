-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCx4.mb_L_iter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:16:16.893159+00:00
-- url     : https://prove2.me/submissions/a0a8a6f3-fc45-4d7a-85a5-beb44d83469e

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Theorems.hex_18.hex_6a.Thm_Formalism_FourierDecayAlt_P_JCx4_mb_L_norm
import Theorems.hex_78.hex_53.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_zero
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_97.hex_a9.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_zero
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx4
open Formalism.FourierDecayAlt.P.BetaSesquilinearity
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.JCx4
theorem _root_.solution (x : Bool × Mat k r) (hx : ‖x.2‖ ≤ 1) (j : ℕ) (g : mbV k r) :
    ‖iteratedFDeriv ℝ j (mb_L x) g‖ ≤ ((2 * r + k + 1 : ℕ) : ℝ) * (1 + ‖g‖) := by
  have hL := mb_L_norm x hx
  have hn : (0 : ℝ) ≤ ((2 * r + k + 1 : ℕ) : ℝ) := by positivity
  have hg : 0 ≤ ‖g‖ := norm_nonneg g
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    calc ‖mb_L x g‖ ≤ ‖mb_L x‖ * ‖g‖ := (mb_L x).le_opNorm g
      _ ≤ ((2 * r + k + 1 : ℕ) : ℝ) * ‖g‖ := by gcongr
      _ ≤ _ := by nlinarith
  | succ j =>
    rw [← norm_iteratedFDeriv_fderiv]
    have e : fderiv ℝ (mb_L x) = fun _ => mb_L x := funext fun y => (mb_L x).fderiv
    rw [e]
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      calc ‖mb_L x‖ ≤ ((2 * r + k + 1 : ℕ) : ℝ) := hL
        _ ≤ _ := by nlinarith
    | succ j =>
      rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
      positivity
end Formalism.FourierDecayAlt.P.JCx4
