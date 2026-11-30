-- Prove2me | solution 1 for BN.exists_add_vecMulVec_of_posSemidef_rank_le_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:53:53.18693+00:00
-- url     : https://prove2.me/submissions/a7b1fcf5-4cd4-4714-8398-d9b4ea40120b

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
import Theorems.hex_91.hex_fa.Thm_BN_IsCompletelyPositive_isHermitian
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
import Theorems.hex_e2.hex_a6.Thm_BN_isHermitian_eq_sum_smul_vecMulVec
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
theorem _root_.solution
    {X : Matrix V V ℝ} (hX : X.PosSemidef) (hr : X.rank ≤ 2) :
    ∃ u v : V → ℝ, X = vecMulVec u u + vecMulVec v v := by
  let hA := hX.isHermitian
  let scaled (k : V) : V → ℝ :=
    Real.sqrt (hA.eigenvalues k) • (hA.eigenvectorBasis k : V → ℝ)
  have hdecomp : X = ∑ k, vecMulVec (scaled k) (scaled k) := by
    have hx : X = ∑ k, hA.eigenvalues k •
        vecMulVec (hA.eigenvectorBasis k : V → ℝ)
          (hA.eigenvectorBasis k : V → ℝ) := by
      simpa [IsHermitian.eigenvectorUnitary_col_eq] using
        isHermitian_eq_sum_smul_vecMulVec hA
    refine hx.trans (Finset.sum_congr rfl fun k _ => ?_)
    have hlam : 0 ≤ hA.eigenvalues k := hX.eigenvalues_nonneg k
    ext i j
    simp only [scaled, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hlam]
  let s := Finset.univ.filter fun k => hA.eigenvalues k ≠ 0
  have hsum : X = ∑ k ∈ s, vecMulVec (scaled k) (scaled k) := by
    rw [hdecomp]
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro k _ hk
    have hlam : hA.eigenvalues k = 0 := by simpa [s, Finset.mem_filter] using hk
    have : scaled k = 0 := by simp [scaled, hlam, Real.sqrt_zero]
    simp [this]
  have hcard : s.card ≤ 2 := by
    have : s.card = Fintype.card {k // hA.eigenvalues k ≠ 0} :=
      (Fintype.card_subtype _).symm
    rwa [this, ← hA.rank_eq_card_non_zero_eigs]
  have hc : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rw [hsum]
  rcases hc with hc | hc | hc
  · refine ⟨0, 0, ?_⟩
    simp [Finset.card_eq_zero.mp hc]
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
    refine ⟨scaled a, 0, ?_⟩
    simp [ha]
  · obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp hc
    refine ⟨scaled a, scaled b, ?_⟩
    simp [hs, Finset.sum_pair hab]
end BN
