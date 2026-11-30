-- Prove2me | solution 1 for BN.SpectralSlice.F_le_turanFactor_mul_inner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:59:29.192415+00:00
-- url     : https://prove2.me/submissions/646fe1c8-516d-41cb-a37a-02c163a0a18c

import Definitions.hex_50.hex_da.Def_BN_Spectral_Perron
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_45.hex_44.Def_BN_M_Main
import Definitions.hex_25.hex_a9.Def_BN_MS_Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_c5.hex_f8.Def_BN_Spectral_Weighted
import Theorems.hex_3b.hex_29.Thm_BN_SpectralSlice_inner_B_X
import Theorems.hex_e3.hex_23.Thm_BN_SpectralSlice_inner_X_X
import Theorems.hex_e5.hex_f9.Thm_BN_SpectralSlice_inner_pos
import Theorems.hex_9b.hex_87.Thm_BN_SpectralSlice_sum_adjMatrix_posPart_sq_le_turanFactor
import Theorems.hex_a0.hex_96.Thm_BN_inner_le_inner_hadamard_posPart
import Theorems.hex_49.hex_35.Thm_BN_inner_hadamard_posPart_le_sqrt
import Theorems.hex_f1.hex_c9.Thm_BN_F_zero
import Theorems.hex_31.hex_fc.Thm_BN_SimpleGraph_two_le_cliqueNum_of_adj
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
import Theorems.hex_15.hex_3d.Thm_BN_inner_eq_sum
import Theorems.hex_dd.hex_af.Thm_BN_inner_self
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_7a.hex_5c.Thm_BN_turanFactor_nonneg
import Theorems.hex_fd.hex_a0.Thm_BN_turanFactor_pos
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
open Matrix Module WithLp Submodule
open scoped InnerProductSpace Matrix
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
variable [Nontrivial n]
open BN.SpectralSlice
variable {hB : B.IsHermitian} {hnn : ∀ i j, 0 ≤ B i j}
variable (s : SpectralSlice hB hnn)
variable {G : SimpleGraph n} [DecidableRel G.Adj]
include s hnn
namespace BN.SpectralSlice
theorem _root_.solution
    (hdiag : ∀ i, B i i = 0)
    (hsupp : ∀ i j, ¬ G.Adj i j → B i j = 0) :
    F hB ≤ turanFactor G * inner B B := by
  haveI : Nonempty n := inferInstance
  by_cases hB0 : B = 0
  · have hF : F hB = 0 := by
      have hin : inner B s.X = 0 := by
        rw [inner_eq_sum]
        exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          have hij : B i j = 0 := by rw [hB0]; rfl
          simp [hij]
      exact (s.inner_B_X.symm.trans hin).trans
        ((F_zero (n := n)).symm.trans F_zero)
    have hBB : inner B B = 0 := by
      rw [inner_eq_sum]
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        have hij : B i j = 0 := by rw [hB0]; rfl
        simp [hij]
    rw [hF, hBB, mul_zero]
  · have hpos : 0 < F hB := by
      rw [← s.inner_X_X]
      exact s.inner_pos hB0
    obtain ⟨i, j, hijB⟩ : ∃ (i : n) (j : n), B i j ≠ 0 := by
      have h : ¬ ∀ (a b : n), B a b = 0 := fun h => hB0 (Matrix.ext h)
      rw [not_forall] at h
      obtain ⟨i, hi⟩ := h
      rw [not_forall] at hi
      obtain ⟨j, hj⟩ := hi
      exact ⟨i, j, hj⟩
    have hijpos : 0 < B i j := lt_of_le_of_ne (hnn i j) hijB.symm
    have hne : i ≠ j := by
      intro hij
      subst hij
      exact hijB (hdiag i)
    have hadj : G.Adj i j := by
      have := hne
      exact Decidable.not_not.mp (mt (hsupp i j) (ne_of_gt hijpos))
    have hω : 2 ≤ G.cliqueNum := SimpleGraph.two_le_cliqueNum_of_adj G hadj
    have ht : 0 ≤ turanFactor G ∧ 0 < turanFactor G :=
      ⟨turanFactor_nonneg G, turanFactor_pos G hω⟩
    have hFnn : 0 ≤ F hB := hpos.le
    have hBB : 0 ≤ inner B B := by
      rw [inner_self]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : inner B s.X ≤ inner B (G.adjMatrix ℝ ⊙ posPart s.X) :=
      inner_le_inner_hadamard_posPart hnn hdiag hsupp
    have h2 : inner B (G.adjMatrix ℝ ⊙ posPart s.X) ≤
        Real.sqrt (inner B B) *
          Real.sqrt (∑ i, ∑ j, G.adjMatrix ℝ i j * (posPart s.X i j) ^ 2) :=
      inner_hadamard_posPart_le_sqrt s.X
    have h3 := s.sum_adjMatrix_posPart_sq_le_turanFactor (G := G)
    have hchain : F hB ≤ Real.sqrt (inner B B) *
        Real.sqrt (∑ i, ∑ j, G.adjMatrix ℝ i j * (posPart s.X i j) ^ 2) := by
      rw [← s.inner_B_X]
      exact h1.trans h2
    have hchain2 : F hB ≤ Real.sqrt (inner B B) * Real.sqrt (turanFactor G * F hB) :=
      hchain.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h3) (Real.sqrt_nonneg _))
    have hprod : 0 ≤ inner B B * (turanFactor G * F hB) :=
      mul_nonneg hBB (mul_nonneg ht.1 hFnn)
    rw [← Real.sqrt_mul hBB] at hchain2
    have hsq : F hB ^ 2 ≤ inner B B * (turanFactor G * F hB) :=
      (Real.le_sqrt hFnn hprod).mp hchain2
    have hrearr : F hB * F hB ≤ (turanFactor G * inner B B) * F hB := by
      convert hsq using 1
      · rw [pow_two]
      · ring
    exact (mul_le_mul_iff_of_pos_right hpos).mp hrearr
end BN.SpectralSlice
