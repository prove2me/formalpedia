-- Prove2me | solution 1 for Formalism.L2.Th1.B.GCob.subst_log_at_variable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:34:37.667019+00:00
-- url     : https://prove2.me/submissions/922ada5c-c2ef-479e-b8cf-0060d6e9969b

import Mathlib
import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_e0.hex_82.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementE
import Definitions.hex_87.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_AtVariableWeierstrassDerivative
import Theorems.hex_b2.hex_c6.Thm_Formalism_L2_Th1_B_GCob_hsL
import Theorems.hex_3e.hex_62.Thm_Formalism_L2_Th1_B_ParE_subst_inVar
import Theorems.hex_50.hex_fb.Thm_Formalism_L2_Th1_B_ParO_subst_inVar
import Theorems.hex_86.hex_7e.Thm_Formalism_L2_Th1_B_subst_at_variable_eq_subst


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
variable {K : Type} [Field K] [CharZero K]
namespace Formalism.L2.Th1.B.GCob
theorem _root_.solution (f : PowerSeries K) (x : Fin 2) {l : PowerSeries K}
    (hl : PowerSeries.constantCoeff l = 0) :
    MvPowerSeries.subst ![at1 (0 : Fin 2) l, at1 1 l] (at1 x f) =
      at1 x (PowerSeries.subst l f) := by
  rw [subst_at_variable_eq_subst f x (hsL hl), ParE.subst_inVar x f hl]
  fin_cases x <;> rfl
end Formalism.L2.Th1.B.GCob
