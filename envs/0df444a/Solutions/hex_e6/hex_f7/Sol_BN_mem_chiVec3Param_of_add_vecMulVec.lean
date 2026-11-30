-- Prove2me | solution 1 for BN.mem_chiVec3Param_of_add_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:59:02.458181+00:00
-- url     : https://prove2.me/submissions/1e07bcea-d62d-46c2-97a6-6c27d8c09458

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
import Theorems.hex_da.hex_cf.Thm_BN_sum_diag_sq_le_inner_offEdgeMatrix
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
theorem _root_.solution {X : Matrix V V ℝ} {u v : V → ℝ}
    (hX : X = vecMulVec u u + vecMulVec v v)
    (hnorm : inner (offEdgeMatrix G) (X ⊙ X) = 1)
    (hnn : ∀ i j, G.Adj i j → 0 ≤ X i j) :
    (u, v) ∈ chiVec3Param G := by
  have hdiag (i : V) : X i i = u i ^ 2 + v i ^ 2 := by
    simp [hX, vecMulVec_apply, pow_two]
  have hsum : ∑ i, X i i ^ 2 ≤ 1 := by
    simpa [hnorm] using sum_diag_sq_le_inner_offEdgeMatrix (G := G) X
  have hbound (w : V → ℝ) (hw : ∀ i, w i ^ 2 ≤ X i i) (i : V) :
      w i ∈ Icc (-1 : ℝ) 1 := by
    have hXii : 0 ≤ X i i := by
      rw [hdiag]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hXle : X i i ≤ 1 := by
      have : X i i ^ 2 ≤ 1 :=
        (Finset.single_le_sum (fun j _ => sq_nonneg (X j j)) (Finset.mem_univ i)).trans hsum
      exact (sq_le_one_iff₀ hXii).1 this
    have : w i ^ 2 ≤ 1 := (hw i).trans hXle
    exact abs_le.mp ((sq_le_one_iff_abs_le_one (w i)).1 this)
  refine ⟨fun i => hbound u (fun i => by rw [hdiag]; linarith [sq_nonneg (v i)]) i,
    fun i => hbound v (fun i => by rw [hdiag]; linarith [sq_nonneg (u i)]) i, ?_, ?_⟩
  · simpa [hX] using hnorm
  · simpa [hX] using hnn
end BN
