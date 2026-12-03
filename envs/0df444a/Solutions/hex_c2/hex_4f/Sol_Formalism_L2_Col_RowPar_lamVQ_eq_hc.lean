-- Prove2me | solution 1 for Formalism.L2.Col.RowPar.lamVQ_eq_hc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T06:33:29.47168+00:00
-- url     : https://prove2.me/submissions/fbd2b8fd-ecb2-4761-a22c-735c57425924

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_36.hex_10.Thm_Formalism_L2_Col_RowPar_cast_pOf
import Theorems.hex_3f.hex_9a.Thm_Formalism_L2_Col_RowPar_cast_qOf
import Theorems.hex_ae.hex_cc.Thm_Formalism_L2_Col_RowPar_cast_nV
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
theorem _root_.solution (S : RowPar R) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ R.m) (i : Fin R.nV) :
    S.lamVQ j i = (S.hcV j i.1 - 1 / 2) - rhoVec R.nV i := by
  have hp := cast_pOf (R := R) h1
  have hq := cast_qOf (R := R) h2
  have hn := cast_nV (R := R)
  unfold RowPar.lamVQ RowPar.hcV RowPar.aPlus RowPar.aMinusRev RowPar.dV rhoVec
  split_ifs with c1 c2
  · rw [show i.1 + 1 - 1 = i.1 by omega]
    push_cast
    simp only [hp, hq, hn]
    ring
  · push_cast [Nat.cast_sub (show pOf R j ≤ i.1 by omega)]
    simp only [hp, hq, hn]
    ring
  · rw [show j + (i.1 - (pOf R j + R.t) + 1) - 1 = j + (i.1 - (pOf R j + R.t)) by omega]
    push_cast [Nat.cast_sub (show pOf R j + R.t ≤ i.1 by omega)]
    simp only [hp, hq, hn]
    ring
end Formalism.L2.Col.RowPar
