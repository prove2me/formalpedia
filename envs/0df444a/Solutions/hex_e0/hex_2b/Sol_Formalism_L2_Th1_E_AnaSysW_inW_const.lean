-- Prove2me | solution 1 for Formalism.L2.Th1.E.AnaSysW.inW_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:13:20.765832+00:00
-- url     : https://prove2.me/submissions/6cb3cf70-51d4-458f-b2eb-e982cb3b70b2

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Theorems.hex_51.hex_c9.Thm_Formalism_L2_Th1_E_AnaSysW_lgS
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_e9.hex_23.Thm_Formalism_L2_Th1_E_AnaSys_lgS
import Theorems.hex_27.hex_79.Thm_Formalism_L2_Th1_F_taylorRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.AnaSysW
open Formalism.L2.Th1
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (W : WeierstrassCurve ℂ_[l])
namespace Formalism.L2.Th1.E.AnaSysW
theorem _root_.solution (c : ℂ) : inW l ι W (fun _ => c) = C (ι c) := by
  unfold inW
  rw [F.taylorRing.2.1 c, PowerSeries.map_C]
  first
  | exact PowerSeries.subst_C (lgS (W := W)) _
  | exact PowerSeries.subst_C (ha := lgS (W := W)) _
  | (rw [← PowerSeries.coe_substAlgHom (lgS (W := W))]; exact (PowerSeries.substAlgHom _).commutes _)
  | simp [PowerSeries.subst_C, lgS]
end Formalism.L2.Th1.E.AnaSysW
