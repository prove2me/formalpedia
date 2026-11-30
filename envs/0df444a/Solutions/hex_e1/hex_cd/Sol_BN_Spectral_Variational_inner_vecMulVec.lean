-- Prove2me | solution 1 for BN.Spectral.Variational.inner_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:48:39.549132+00:00
-- url     : https://prove2.me/submissions/19cc880d-9f50-4fb1-aa33-f7aa8dc3a4ee

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_d0.hex_b3.Def_BN_Spectral_Variational
import Theorems.hex_15.hex_3d.Thm_BN_inner_eq_sum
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
theorem _root_.solution (C : Matrix n n ℝ) (u : n → ℝ) :
    inner C (vecMulVec u u) = u ⬝ᵥ C *ᵥ u := by
  rw [inner_eq_sum]
  simp_rw [vecMulVec_apply]
  have h : ∑ i, ∑ j, C i j * (u i * u j) = ∑ i, u i * ∑ j, C i j * u j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      ∑ j, C i j * (u i * u j) = ∑ j, u i * (C i j * u j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      _ = u i * ∑ j, C i j * u j := (Finset.mul_sum _ _ _).symm
  rw [h]
  simp [dotProduct, mulVec]
end BN
