-- Prove2me | solution 1 for BN.variational_lemma
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:50:05.732373+00:00
-- url     : https://prove2.me/submissions/bb466cdb-87cf-4877-be6b-fccd7761a368

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_d0.hex_b3.Def_BN_Spectral_Variational
import Theorems.hex_28.hex_9f.Thm_BN_rayleigh_le_lambdaMax
import Theorems.hex_de.hex_0a.Thm_BN_exists_rankTwo_writing
import Theorems.hex_76.hex_29.Thm_BN_orthonormal_pair_le_lambdaMax_add_lambdaSecond
import Theorems.hex_59.hex_8f.Thm_BN_Spectral_Variational_inner_smul_vecMulVec
import Theorems.hex_06.hex_d6.Thm_BN_Spectral_Variational_inner_vecMulVec_vecMulVec
import Theorems.hex_7d.hex_a4.Thm_BN_inner_rankTwo
import Theorems.hex_cf.hex_72.Thm_BN_inner_self_rankTwo
import Theorems.hex_38.hex_8b.Thm_BN_cauchySchwarz_two
import Theorems.hex_34.hex_d9.Thm_BN_exists_card_one_writing
import Theorems.hex_14.hex_69.Thm_BN_F_eq
import Theorems.hex_15.hex_3d.Thm_BN_inner_eq_sum
import Theorems.hex_b6.hex_46.Thm_BN_inner_smul_left
import Theorems.hex_4b.hex_17.Thm_BN_inner_smul_right
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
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
      rw [hXeq, inner_smul_vecMulVec]
      have hXX : inner (α • vecMulVec u u) (α • vecMulVec u u) = α ^ 2 := by
        simp [inner_smul_left, inner_smul_right, inner_vecMulVec_vecMulVec, hu, pow_two]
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
end BN
