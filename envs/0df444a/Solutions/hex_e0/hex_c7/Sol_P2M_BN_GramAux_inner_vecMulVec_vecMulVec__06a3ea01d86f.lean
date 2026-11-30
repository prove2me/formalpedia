-- Prove2me | solution 1 for P2M_BN_GramAux_inner_vecMulVec_vecMulVec__06a3ea01d86f
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:00:09.192879+00:00
-- url     : https://prove2.me/submissions/d5ef2e77-cd31-487a-b883-6f71387de18d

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
import Theorems.hex_80.hex_91.Thm_BN_GramAux_vecMulVec_mulVec_real
import Theorems.hex_3c.hex_89.Thm_P2M_BN_GramAux_inner_vecMulVec__434eb6c13f30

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
theorem _root_.solution (u v : n → ℝ) :
    inner (vecMulVec u u) (vecMulVec v v) = (u ⬝ᵥ v) ^ 2 := by
  rw [inner_vecMulVec', vecMulVec_mulVec_real, dotProduct_smul, smul_eq_mul,
    mul_comm, dotProduct_comm, pow_two]
end BN.GramAux
