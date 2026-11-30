-- Prove2me | solution 1 for Formalism.L2.Th1.B.GCob.GCob_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:07:08.16913+00:00
-- url     : https://prove2.me/submissions/1676a4a0-8a66-4f93-bb43-36336bbcffd1

import Mathlib
import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_e0.hex_82.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementE
import Definitions.hex_87.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_AtVariableWeierstrassDerivative
import Theorems.hex_ec.hex_2e.Thm_Formalism_L2_Th1_B_GCob_wl_mul_g
import Theorems.hex_87.hex_1a.Thm_Formalism_L2_Th1_B_GCob_ne_zero_of_law
import Theorems.hex_b0.hex_f0.Thm_Formalism_L2_Th1_B_GCob_subst_wg
import Theorems.hex_1c.hex_3e.Thm_Formalism_L2_Th1_B_GCob_at_variable_weierstrass_derivative
import Theorems.hex_96.hex_a7.Thm_Formalism_L2_Th1_B_GCob_X_ne
import Theorems.hex_67.hex_f8.Thm_Formalism_L2_Th1_B_GCob_four_ne
import Theorems.hex_c1.hex_89.Thm_Formalism_L2_Th1_B_GCob_wadd_law
import Theorems.hex_56.hex_1d.Thm_Formalism_L2_Th1_B_GCob_alg_core
import Theorems.hex_da.hex_fd.Thm_Formalism_ELL_WeierstrassChordSeries_X_ne
import Theorems.hex_6e.hex_0e.Thm_Formalism_L2_Th1_B_Det_X_ne
import Theorems.hex_bd.hex_a1.Thm_Formalism_L2_Th1_B_ParO_log_law
import Theorems.hex_9b.hex_69.Thm_Formalism_L2_Th1_B_X_ne
import Theorems.hex_48.hex_4a.Thm_Formalism_L2_Th1_B_wOfWp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.GCob
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (Simeq at1 cob)
namespace Formalism.L2.Th1.B.GCob
theorem _root_.solution (hW : WAdd) (hP : WPrimeU) : GCob := by
  intro K _ _ _ g2 g3 c0 a1 a3 xT yT P l i ep F hWp hL hC hC3 hT he
  have hl := hL.2.2.1
  have hIW := wOfWp K g2 g3 (xT + c0) P hWp he
  have E1 := wadd_law hl hL.1 (ParO.log_law hL) (hW K _ _ _ hIW)
  have hp := hP K g2 g3 c0 a1 a3 xT yT P l i ep F hWp hL hC hC3 hT
  have hg := wl_mul_g (xT := xT) hl (ne_zero_of_law hL) hC.2.2.1
  unfold LT
  exact alg_core four_ne E1 (at_variable_weierstrass_derivative 0 hp) (at_variable_weierstrass_derivative 1 hp)
    (subst_wg (MvPowerSeries.constantCoeff_X (0 : Fin 2)) hg)
    (subst_wg (MvPowerSeries.constantCoeff_X (1 : Fin 2)) hg) (subst_wg hL.1 hg)
    (X_ne 0) (X_ne 1)
end Formalism.L2.Th1.B.GCob
