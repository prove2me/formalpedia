-- Prove2me | solution 1 for Formalism.L2.Col.gaussBin_mul_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:40:37.051355+00:00
-- url     : https://prove2.me/submissions/0b526f97-1a1f-4e74-8f3d-cea6ff9e84bf

import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Theorems.hex_dc.hex_7c.Thm_Formalism_L2_Col_hcnt_prod_succ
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
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
namespace Formalism.L2.Col
theorem _root_.solution (q n i : ℕ) :
    (gaussBin q n i : ℤ) * ∏ j ∈ Finset.range i, ((q : ℤ) ^ i - (q : ℤ) ^ j) =
      ∏ j ∈ Finset.range i, ((q : ℤ) ^ n - (q : ℤ) ^ j) := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => rw [show gaussBin q 0 0 = 1 from rfl]; simp
    | succ i =>
      rw [show gaussBin q 0 (i + 1) = 0 from rfl, Nat.cast_zero, zero_mul]
      exact (Finset.prod_eq_zero (Finset.mem_range.2 (Nat.succ_pos i)) (by simp)).symm
  | succ n ih =>
    cases i with
    | zero => rw [show gaussBin q (n + 1) 0 = 1 from rfl]; simp
    | succ i =>
      have hG : ((gaussBin q (n + 1) (i + 1) : ℕ) : ℤ) =
          (gaussBin q n i : ℤ) + (q : ℤ) ^ (i + 1) * (gaussBin q n (i + 1) : ℤ) := by
        rw [show gaussBin q (n + 1) (i + 1) = gaussBin q n i + q ^ (i + 1) * gaussBin q n (i + 1) from rfl]
        push_cast; ring
      have h1 := ih i
      have h2 := ih (i + 1)
      have e1 := hcnt_prod_succ (q : ℤ) i i
      have e2 := hcnt_prod_succ (q : ℤ) n i
      have e3 : ∏ j ∈ Finset.range (i + 1), ((q : ℤ) ^ n - (q : ℤ) ^ j) =
          (∏ j ∈ Finset.range i, ((q : ℤ) ^ n - (q : ℤ) ^ j)) * ((q : ℤ) ^ n - (q : ℤ) ^ i) :=
        Finset.prod_range_succ _ _
      rw [hG]
      linear_combination (gaussBin q n i : ℤ) * e1 + ((q : ℤ) ^ (i + 1) - 1) * (q : ℤ) ^ i * h1 +
        (q : ℤ) ^ (i + 1) * h2 + (q : ℤ) ^ (i + 1) * e3 - e2
end Formalism.L2.Col
