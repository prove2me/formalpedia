-- Prove2me | solution 1 for OlevskiiGram.extendByZero_mem_constraintPolytope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:36:08.049131+00:00
-- url     : https://prove2.me/submissions/7f096376-e0a6-4c08-8429-1ebc5fdad151

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
import Theorems.hex_c0.hex_9b.Thm_OlevskiiGram_realDot_extendByZero_dropLastConstraints
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {ι : Type*} [Fintype ι] {m : ℕ}
    (u : ι → Fin (m + 1) → ℝ) {x : Fin m → ℝ}
    (hx : x ∈ constraintPolytope (dropLastConstraints u)) :
    extendByZero x ∈ constraintPolytope u := by
  intro j
  simpa [realDot_extendByZero_dropLastConstraints] using hx j
end OlevskiiGram
