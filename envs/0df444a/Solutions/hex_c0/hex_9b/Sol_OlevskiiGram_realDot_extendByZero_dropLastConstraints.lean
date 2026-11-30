-- Prove2me | solution 1 for OlevskiiGram.realDot_extendByZero_dropLastConstraints
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:58:54.846123+00:00
-- url     : https://prove2.me/submissions/860ada40-7e02-4419-bb49-8ba95c1e88b9

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {ι : Type*} {m : ℕ}
    (u : ι → Fin (m + 1) → ℝ) (x : Fin m → ℝ) (j : ι) :
    realDot (extendByZero x) (u j) =
      realDot x (dropLastConstraints u j) := by
  unfold realDot dropLastConstraints
  rw [Fin.sum_univ_castSucc]
  simp
end OlevskiiGram
