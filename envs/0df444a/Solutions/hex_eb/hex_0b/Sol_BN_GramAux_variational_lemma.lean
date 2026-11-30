-- Prove2me | solution 1 for BN.GramAux.variational_lemma
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:05:24.071224+00:00
-- url     : https://prove2.me/submissions/e2bf0d7d-6974-46ea-96bd-29ab210b79dd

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
import Theorems.hex_35.hex_46.Thm_BN_GramAux_rayleigh_le_lambdaMax
import Theorems.hex_bb.hex_2b.Thm_BN_GramAux_exists_rankTwo_writing
import Theorems.hex_59.hex_b2.Thm_BN_GramAux_orthonormal_pair_le_lambdaMax_add_lambdaSecond
import Theorems.hex_8a.hex_7e.Thm_P2M_BN_GramAux_inner_smul_vecMulVec__d40d28823395
import Theorems.hex_e0.hex_c7.Thm_P2M_BN_GramAux_inner_vecMulVec_vecMulVec__06a3ea01d86f
import Theorems.hex_47.hex_35.Thm_BN_GramAux_inner_rankTwo
import Theorems.hex_af.hex_75.Thm_BN_GramAux_inner_self_rankTwo
import Theorems.hex_29.hex_d6.Thm_BN_GramAux_cauchySchwarz_two
import Theorems.hex_c8.hex_1b.Thm_BN_GramAux_exists_card_one_writing
import Theorems.hex_14.hex_69.Thm_BN_F_eq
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
import Theorems.hex_b6.hex_46.Thm_BN_inner_smul_left
import Theorems.hex_4b.hex_17.Thm_BN_inner_smul_right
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
open Matrix
open scoped Matrix
open BN.GramAux
open Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN.GramAux
theorem _root_.solution (hB : B.IsHermitian) {X : Matrix n n ℝ}
    (hX : X.PosSemidef) (hr : X.rank ≤ 2) :
    inner B X ≤ Real.sqrt (F hB) * Real.sqrt (inner X X) := by
  by_cases hnt : Nontrivial n
  · haveI := hnt
    obtain ⟨u, v, α, β, hβ, hβα, hu, hv, huv, hXeq⟩ :=
      exists_rankTwo_writing hX hr
    have hα : 0 ≤ α := hβ.trans hβα
    rw [hXeq, inner_rankTwo, inner_self_rankTwo hu hv huv]
    have hcomb :
        α * (u ⬝ᵥ B *ᵥ u) + β * (v ⬝ᵥ B *ᵥ v) =
          (α - β) * (u ⬝ᵥ B *ᵥ u) +
            β * (u ⬝ᵥ B *ᵥ u + v ⬝ᵥ B *ᵥ v) := by ring
    rw [hcomb]
    have hR := rayleigh_le_lambdaMax hB hu
    have h2 := orthonormal_pair_le_lambdaMax_add_lambdaSecond hB hu hv huv
    have hle :
        (α - β) * (u ⬝ᵥ B *ᵥ u) +
            β * (u ⬝ᵥ B *ᵥ u + v ⬝ᵥ B *ᵥ v) ≤
          (α - β) * lambdaMax hB + β * (lambdaMax hB + lambdaSecond hB) :=
      add_le_add (mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hβα))
        (mul_le_mul_of_nonneg_left h2 hβ)
    have hsimp :
        (α - β) * lambdaMax hB + β * (lambdaMax hB + lambdaSecond hB) =
          α * lambdaMax hB + β * lambdaSecond hB := by ring
    refine (hle.trans_eq hsimp).trans ?_
    have hpos :
        α * lambdaMax hB + β * lambdaSecond hB ≤
          α * max (lambdaMax hB) 0 + β * max (lambdaSecond hB) 0 :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hα)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ)
    refine hpos.trans ?_
    have hCS := cauchySchwarz_two α β (max (lambdaMax hB) 0) (max (lambdaSecond hB) 0)
    have hF : F hB = (max (lambdaMax hB) 0) ^ 2 + (max (lambdaSecond hB) 0) ^ 2 :=
      F_eq hB
    simpa [hF, mul_comm] using hCS
  · have hcard : Fintype.card n ≤ 1 :=
      Nat.not_lt.mp (mt Fintype.one_lt_card_iff_nontrivial.mp hnt)
    by_cases hpos : 0 < Fintype.card n
    · have hn : Fintype.card n = 1 := le_antisymm hcard hpos
      haveI : Nonempty n := Fintype.card_pos_iff.mp hpos
      obtain ⟨u, α, hα, hu, hXeq⟩ := exists_card_one_writing hn hX
      rw [hXeq, inner_smul_vecMulVec']
      have hXX : inner (α • vecMulVec u u) (α • vecMulVec u u) = α ^ 2 := by
        simp [inner_smul_left, inner_smul_right, inner_vecMulVec_vecMulVec', hu, pow_two]
      rw [hXX]
      have hR := rayleigh_le_lambdaMax hB hu
      have hle : α * (u ⬝ᵥ B *ᵥ u) ≤ α * max (lambdaMax hB) 0 :=
        mul_le_mul_of_nonneg_left (hR.trans (le_max_left _ _)) hα
      refine hle.trans ?_
      have hF : F hB = (max (lambdaMax hB) 0) ^ 2 := by
        unfold F lambdaMax eigs₀
        have hz : 0 < Fintype.card n := hpos
        have h1 : ¬ 1 < Fintype.card n := by rw [hn]; norm_num
        rw [dif_pos hz, dif_neg h1]
      have hCS := cauchySchwarz_two α 0 (max (lambdaMax hB) 0) 0
      simpa [hF, mul_comm] using hCS
    · have hF : F hB = 0 := by
        unfold F
        rw [dif_neg hpos]
      have hinter : inner B X = 0 := by
        have : IsEmpty n := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hpos)
        simp [inner_eq_sum]
      simp [hF, hinter]
end BN.GramAux
