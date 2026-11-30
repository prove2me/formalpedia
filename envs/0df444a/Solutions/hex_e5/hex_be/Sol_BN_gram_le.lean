-- Prove2me | solution 1 for BN.gram_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:12:09.91632+00:00
-- url     : https://prove2.me/submissions/b93396ef-8c84-4ee4-8ba7-3286cec06de3

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c5.hex_f8.Def_BN_Spectral_Weighted
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
import Theorems.hex_eb.hex_0b.Thm_BN_GramAux_variational_lemma
import Theorems.hex_5a.hex_6c.Thm_BN_isSymm_adjMatrix_hadamard_posPart
import Theorems.hex_06.hex_e5.Thm_BN_adjMatrix_hadamard_posPart_nonneg
import Theorems.hex_2a.hex_aa.Thm_BN_adjMatrix_hadamard_posPart_diag
import Theorems.hex_a7.hex_0c.Thm_BN_adjMatrix_hadamard_posPart_eq_zero_of_not_adj
import Theorems.hex_a7.hex_93.Thm_BN_inner_adjMatrix_hadamard_posPart
import Theorems.hex_b6.hex_0a.Thm_BN_inner_adjMatrix_hadamard_posPart_self
import Theorems.hex_91.hex_fa.Thm_BN_IsCompletelyPositive_isHermitian
import Theorems.hex_ab.hex_8c.Thm_BN_IsTotallyNonneg_apply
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
import Theorems.hex_dd.hex_af.Thm_BN_inner_self
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_7a.hex_5c.Thm_BN_turanFactor_nonneg
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_0c.hex_d9.Thm_BN_weighted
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
open Matrix
open scoped Matrix
variable {V : Type*}
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace BN
theorem _root_.solution [Fintype V] [DecidableEq V] {X : Matrix V V ℝ}
    (hX : X.PosSemidef) (hr : X.rank ≤ 2) :
    ∑ i, ∑ j, G.adjMatrix ℝ i j * (posPart X i j) ^ 2 ≤
      turanFactor G * inner X X := by
  set B := G.adjMatrix ℝ ⊙ posPart X
  have hXsymm : X.IsSymm := isHermitian_iff_isSymm.mp hX.isHermitian
  have hBsymm : B.IsSymm := isSymm_adjMatrix_hadamard_posPart hXsymm
  have hB : B.IsHermitian := isHermitian_iff_isSymm.mpr hBsymm
  have hnn : ∀ i j, 0 ≤ B i j := adjMatrix_hadamard_posPart_nonneg X
  have hdiag : ∀ i, B i i = 0 := adjMatrix_hadamard_posPart_diag X
  have hsupp : ∀ i j, ¬ G.Adj i j → B i j = 0 := fun _ _ hij =>
    adjMatrix_hadamard_posPart_eq_zero_of_not_adj hij
  have hsum : inner B B = ∑ i, ∑ j, G.adjMatrix ℝ i j * (posPart X i j) ^ 2 :=
    inner_adjMatrix_hadamard_posPart_self X
  have hBX : inner B X = inner B B := inner_adjMatrix_hadamard_posPart X
  have hBB : 0 ≤ inner B B := by
    rw [inner_self]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hXX : 0 ≤ inner X X := by
    rw [inner_self]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← hsum]
  by_cases hT : inner B B = 0
  · rw [hT]
    by_cases hne : Nonempty V
    · haveI := hne
      exact mul_nonneg (turanFactor_nonneg G) hXX
    · have : IsEmpty V := not_nonempty_iff.mp hne
      have hXX0 : inner X X = 0 := by
        simp [inner_self]
      simp [hXX0]
  · have hTpos : 0 < inner B B := lt_of_le_of_ne hBB (Ne.symm hT)
    haveI : Nontrivial V := by
      have hex : ∃ i j, B i j ≠ 0 := by
        by_contra h
        push Not at h
        apply hT
        rw [inner_self]
        simp [h]
      obtain ⟨i, j, hij⟩ := hex
      have hadj : G.Adj i j := by
        by_contra nadj
        exact hij (hsupp i j nadj)
      exact ⟨⟨i, j, hadj.ne⟩⟩
    have hF := weighted (B := B) (G := G) hB hnn hdiag hsupp
    have ht : 0 ≤ turanFactor G := turanFactor_nonneg G
    have hvar := GramAux.variational_lemma (B := B) hB hX hr
    have hTle : inner B B ≤ Real.sqrt (F hB) * Real.sqrt (inner X X) := by
      rwa [← hBX]
    have hFsqrt : Real.sqrt (F hB) ≤ Real.sqrt (turanFactor G * inner B B) :=
      Real.sqrt_le_sqrt hF
    have hchain : inner B B ≤
        Real.sqrt (turanFactor G * inner B B) * Real.sqrt (inner X X) :=
      hTle.trans (mul_le_mul_of_nonneg_right hFsqrt (Real.sqrt_nonneg _))
    have hprod : 0 ≤ (turanFactor G * inner B B) * inner X X :=
      mul_nonneg (mul_nonneg ht hBB) hXX
    rw [← Real.sqrt_mul (mul_nonneg ht hBB)] at hchain
    have hsq : inner B B ^ 2 ≤ (turanFactor G * inner B B) * inner X X :=
      (Real.le_sqrt hBB hprod).mp hchain
    have hrearr : inner B B * inner B B ≤
        (turanFactor G * inner X X) * inner B B := by
      convert hsq using 1
      · rw [pow_two]
      · ring
    exact (mul_le_mul_iff_of_pos_right hTpos).mp hrearr
end BN
