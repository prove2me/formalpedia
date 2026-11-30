-- Prove2me | solution 1 for BN.tendsto_MX_extend_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:26:56.066973+00:00
-- url     : https://prove2.me/submissions/c858e464-00c6-4d8b-a0cf-265530c7401b

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Theorems.hex_5c.hex_37.Thm_P2M_BN_configExtend__castSucc_089b21209123
import Theorems.hex_e6.hex_b4.Thm_P2M_BN_configExtend__last_25fc774a4db8
import Theorems.hex_7d.hex_48.Thm_BN_configExtendx_castSucc
import Theorems.hex_ec.hex_be.Thm_BN_configExtendx_last
import Theorems.hex_22.hex_04.Thm_BN_MX_extend_submatrix_of_ne
import Theorems.hex_2b.hex_a3.Thm_BN_MX_extend_submatrix_diag
import Theorems.hex_14.hex_a0.Thm_BN_IsCompletelyPositive_add
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix
import Theorems.hex_2d.hex_92.Thm_BN_IsTotallyNonneg_mul
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_b4.hex_c1.Thm_BN_idxY_eq_iff
import Theorems.hex_cd.hex_10.Thm_BN_idxY_ne_idxZ
import Theorems.hex_7b.hex_2f.Thm_BN_idxY_ne_idxZ0
import Theorems.hex_aa.hex_92.Thm_BN_idxZ_eq_iff
import Theorems.hex_a8.hex_56.Thm_BN_idxZ_ne_idxZ0
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
attribute [local simp] BN.cVec_one
attribute [local simp] BN.cVec_two
attribute [local simp] BN.cVec_zero
attribute [local simp] BN.idxY_eq_iff
attribute [local simp] BN.idxY_ne_idxZ
attribute [local simp] BN.idxY_ne_idxZ0
attribute [local simp] BN.idxZ_eq_iff
attribute [local simp] BN.idxZ_ne_idxZ0
attribute [local simp] BN.posPart_apply
attribute [local simp] BN.row3_one
attribute [local simp] BN.row3_two
attribute [local simp] BN.row3_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two
attribute [local simp] BN.v_zero
attribute [local simp] BN.yVec_one
attribute [local simp] BN.yVec_zero
attribute [local simp] BN.z0_one
attribute [local simp] BN.z0_zero
attribute [local simp] BN.zVec_one
attribute [local simp] BN.zVec_zero


attribute [local simp] BN.configExtendρ_castSucc
attribute [local simp] BN.configExtendρ_last
attribute [local simp] BN.configExtendx_castSucc
attribute [local simp] BN.configExtendx_last

set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (xstar : ℝ) :
    Tendsto (fun ε : ℝ =>
        (M (Xconfig s t (configExtendρ ρ ε)
            (configExtendx x xstar))).submatrix
          configIdxEmbed configIdxEmbed)
      (𝓝[>] 0) (𝓝 (M (Xconfig s t ρ x))) := by
  refine tendsto_pi_nhds.2 fun α => tendsto_pi_nhds.2 fun β => ?_
  rcases eq_or_ne α β with rfl | hne
  · set c := configVec s t ρ x α 0 * xstar + configVec s t ρ x α 1
    have hform :
        Tendsto (fun ε : ℝ =>
            M (Xconfig s t ρ x) α α +
              if c < 0 then ε * c ^ 2 else 0)
          (𝓝[>] 0) (𝓝 (M (Xconfig s t ρ x) α α)) := by
      by_cases hc : c < 0
      · simp only [hc, ite_true]
        have hlim :
            Tendsto (fun ε : ℝ => M (Xconfig s t ρ x) α α + ε * c ^ 2)
              (𝓝[>] 0) (𝓝 (M (Xconfig s t ρ x) α α + 0 * c ^ 2)) :=
          tendsto_const_nhds.add
            ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul
              tendsto_const_nhds)
        simpa using hlim
      · simp only [hc, ite_false, add_zero]
        exact tendsto_const_nhds
    have heq :
        (fun ε : ℝ =>
          (M (Xconfig s t (configExtendρ ρ ε)
              (configExtendx x xstar))).submatrix configIdxEmbed
              configIdxEmbed α α) =ᶠ[𝓝[>] (0 : ℝ)]
          fun ε => M (Xconfig s t ρ x) α α +
            if c < 0 then ε * c ^ 2 else 0 :=
      eventually_of_mem self_mem_nhdsWithin fun ε hε => by
        have hε' : 0 < ε := hε
        simp [submatrix_apply, MX_extend_submatrix_diag s t ρ x hε' xstar α, c]
    exact hform.congr' heq.symm
  · refine tendsto_const_nhds.congr fun ε => ?_
    simp [submatrix_apply, MX_extend_submatrix_of_ne s t ρ x ε xstar hne]
end BN
