-- Prove2me | solution 1 for Formalism.L2.Th1.B.Half.fibre_map_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:38:57.818691+00:00
-- url     : https://prove2.me/submissions/e8507f8b-62ec-4bc8-be7e-02fd05726244

import Mathlib
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_1c.hex_3b.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftAnalyticW
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_74.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementJ
import Definitions.hex_01.hex_87.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_NormXLeOneOfNotInKernel
import Theorems.hex_8a.hex_32.Thm_Formalism_L2_Th1_B_Half_map_rescale
import Theorems.hex_13.hex_60.Thm_Formalism_L2_Th1_B_Half_map_wpShift
import Theorems.hex_10.hex_c3.Thm_Formalism_L2_Th1_B_Half_second_log_derivative_map
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Half
open Formalism.L2.Th1.F (MulStable IsKerReps)
open Formalism.L2.Th1.E (Unif ptW px IntCurve)
open Formalism.L2.Th1.C (wpShift HasSecondLogDeriv)
open Formalism.ELL (InFormalGroupPoints)
namespace Formalism.L2.Th1.B.Half
theorem _root_.solution : FibreMap := by
  intro K K' _ _ _ _ j P tr ι _ c wp wm al S h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · intro Q
    have := second_log_derivative_map j (h1 Q)
    have e2 : PowerSeries.map j (2 : PowerSeries K) = 2 := map_ofNat _ 2
    rw [map_wpShift] at this
    simpa [e2] using this
  · have := congrArg (PowerSeries.map j) h2
    simpa [map_rescale] using this
end Formalism.L2.Th1.B.Half
