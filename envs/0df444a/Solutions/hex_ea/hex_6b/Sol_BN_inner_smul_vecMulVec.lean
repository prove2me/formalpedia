-- Prove2me | solution 1 for BN.inner_smul_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:26:28.759581+00:00
-- url     : https://prove2.me/submissions/ccd6cb44-8d59-4fd6-bac7-ed65f6701f74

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
import Theorems.hex_4b.hex_17.Thm_BN_inner_smul_right
import Theorems.hex_6c.hex_2a.Thm_BN_inner_vecMulVec


set_option autoImplicit true
open BN
open Matrix Module WithLp Submodule
open scoped InnerProductSpace Matrix
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
namespace BN
theorem _root_.solution (r : ℝ) (C : Matrix n n ℝ) (u : n → ℝ) :
    inner C (r • vecMulVec u u) = r * (u ⬝ᵥ C *ᵥ u) := by
  rw [inner_smul_right, inner_vecMulVec]
end BN
