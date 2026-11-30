-- Prove2me | solution 1 for OlevskiiGram.realDot_self_fin_eq_sum_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:32:52.374813+00:00
-- url     : https://prove2.me/submissions/e69a5003-5c7f-438a-bac9-4a2eb51f0aa7

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution {n : ℕ} (x : Fin n → ℝ) :
    realDot x x = ∑ i : Fin n, x i ^ 2 := by
  simp [realDot, pow_two]
end OlevskiiGram
