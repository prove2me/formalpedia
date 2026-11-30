-- Prove2me | solution 1 for BN.inner_self_rankTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:00:47.9555+00:00
-- url     : https://prove2.me/submissions/dff8b47c-700b-4deb-9234-a76af41ca886

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_d0.hex_b3.Def_BN_Spectral_Variational
import Theorems.hex_06.hex_d6.Thm_BN_Spectral_Variational_inner_vecMulVec_vecMulVec
import Theorems.hex_8d.hex_6c.Thm_BN_inner_add_left
import Theorems.hex_d1.hex_19.Thm_BN_inner_add_right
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
theorem _root_.solution {u v : n → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (huv : u ⬝ᵥ v = 0) (α β : ℝ) :
    inner (α • vecMulVec u u + β • vecMulVec v v)
        (α • vecMulVec u u + β • vecMulVec v v) =
      α ^ 2 + β ^ 2 := by
  have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm, huv]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  simp [inner_vecMulVec_vecMulVec, hu, hv, huv, hvu]
  ring
end BN
