-- Prove2me | solution 1 for Formalism.L2.Col.RowPar.lamVQ_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:40:00.496998+00:00
-- url     : https://prove2.me/submissions/b360e586-5ff8-424e-9328-3f6ebe6d9b34

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_88.hex_36.Thm_Formalism_L2_Col_anti_sub_rho
import Theorems.hex_c2.hex_4f.Thm_Formalism_L2_Col_RowPar_lamVQ_eq_hc
import Theorems.hex_d2.hex_53.Thm_Formalism_L2_Col_RowPar_hcV_step
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.RowPar
variable {R : Ranks} (P : HCParam R)
namespace Formalism.L2.Col.RowPar
theorem _root_.solution {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ R.m) : Antitone ((of P).lamVQ j) := by
  intro a b hab
  have H := anti_sub_rho (N := R.nV) (fun n => (of P).hcV j n - 1 / 2)
    (fun n hn => by
      show (of P).hcV j (n + 1) - 1 / 2 + 1 ≤ (of P).hcV j n - 1 / 2
      linarith [hcV_step P h1 h2 hn]) hab
  simp only at H
  rw [lamVQ_eq_hc (of P) h1 h2, lamVQ_eq_hc (of P) h1 h2]
  exact H
end Formalism.L2.Col.RowPar
