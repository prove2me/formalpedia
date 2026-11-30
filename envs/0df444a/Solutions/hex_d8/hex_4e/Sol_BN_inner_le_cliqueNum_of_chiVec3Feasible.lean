-- Prove2me | solution 1 for BN.inner_le_cliqueNum_of_chiVec3Feasible
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:28:04.767127+00:00
-- url     : https://prove2.me/submissions/95d549e7-20f0-47a5-934a-9eeb3edc747f

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Definitions.hex_fa.hex_28.Def_BN_Spectral_Conic
import Theorems.hex_9c.hex_8b.Thm_BN_inner_adjMatrix_hadamard_self_nonneg
import Theorems.hex_2f.hex_c3.Thm_BN_inner_adjMatrix_hadamard_le_turanFactor
import Theorems.hex_1d.hex_ce.Thm_BN_inner_self_eq_inner_adjMatrix_hadamard_add_one
import Theorems.hex_b7.hex_15.Thm_BN_one_sub_turanFactor
import Theorems.hex_da.hex_22.Thm_BN_SimpleGraph_one_le_cliqueNum
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_7d.hex_48.Thm_BN_configExtendx_castSucc
import Theorems.hex_ec.hex_be.Thm_BN_configExtendx_last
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
import Theorems.hex_5c.hex_37.Thm_P2M_BN_configExtend__castSucc_089b21209123
import Theorems.hex_e6.hex_b4.Thm_P2M_BN_configExtend__last_25fc774a4db8
attribute [local simp] BN.cVec_one
attribute [local simp] BN.cVec_two
attribute [local simp] BN.cVec_zero
attribute [local simp] BN.configExtendx_castSucc
attribute [local simp] BN.configExtendx_last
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
attribute [local simp] P2M_BN_configExtend__castSucc_089b21209123
attribute [local simp] P2M_BN_configExtend__last_25fc774a4db8



set_option autoImplicit true
open BN
open Matrix Set Submodule
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution [Nonempty V] {X : Matrix V V ℝ}
    (hX : ChiVec3Feasible G X) :
    inner X X ≤ G.cliqueNum := by
  have hgram := inner_adjMatrix_hadamard_le_turanFactor hX
  have hdecomp := inner_self_eq_inner_adjMatrix_hadamard_add_one hX
  have hA := inner_adjMatrix_hadamard_self_nonneg (G := G) X
  have hω : (1 : ℝ) ≤ G.cliqueNum := by exact_mod_cast SimpleGraph.one_le_cliqueNum G
  by_cases hcl : G.cliqueNum = 1
  · have ht : turanFactor G = 0 := by
      rw [turanFactor, hcl]
      norm_num
    have hA0 : inner (G.adjMatrix ℝ) (X ⊙ X) = 0 :=
      le_antisymm (by simpa [ht] using hgram) hA
    have : inner X X = 1 := by linarith
    rw [this, hcl]
    norm_num
  · have hrearr : inner X X * (1 - turanFactor G) ≤ 1 := by
      rw [mul_sub, mul_one]
      linarith
    rw [one_sub_turanFactor (G := G), mul_one_div] at hrearr
    have hωpos : (0 : ℝ) < G.cliqueNum := lt_of_lt_of_le zero_lt_one hω
    exact (div_le_one hωpos).mp hrearr
end BN
