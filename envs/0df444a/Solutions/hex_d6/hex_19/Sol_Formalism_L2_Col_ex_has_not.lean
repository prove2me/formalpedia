-- Prove2me | solution 1 for Formalism.L2.Col.ex_has_not
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:00:58.415612+00:00
-- url     : https://prove2.me/submissions/45f37aa2-67dd-4f08-9905-e45f8bd942e0

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open Polynomial
namespace Formalism.L2.Col
theorem _root_.solution : ¬ HasBlocks 2 (fun _ : Unit => 2) 2 [fun _ => (1 : ℚ)] (exSys 1) := by
  intro h
  have h1 := h ()
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h1
  have h2 := Polynomial.eval_dvd (x := (1 : ℚ)) h1
  have e1 : (blockPoly (1 : ℚ) 2 2).eval 1 = 0 := by simp [blockPoly, Finset.prod_range_succ]
  have e2 : (heckePoly 2 (fun _ : Unit => 2) (exSys 1) ()).eval 1 = 3 := by
    simp [heckePoly, heckePolyOf, exSys, Finset.sum_range_succ]
    norm_num
  rw [e1, e2, zero_dvd_iff] at h2
  norm_num at h2
end Formalism.L2.Col
