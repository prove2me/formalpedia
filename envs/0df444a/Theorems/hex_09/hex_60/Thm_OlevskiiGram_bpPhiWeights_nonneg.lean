-- Prove2me | Theorems.hex_09.hex_60.Thm_OlevskiiGram_bpPhiWeights_nonneg
-- name    : OlevskiiGram.bpPhiWeights_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:59:14.372222+00:00
-- url     : https://prove2.me/theorems/09606214-e70e-5ccb-93b3-6b592f7fd82a
-- title:
--   Olevskii Gram: bp Phi Weights nonneg
-- statement:
--   The Ball--Prodromou coefficient vector is nonnegative under eigenvalue monotonicity.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L264-L271
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L264-L271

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

theorem OlevskiiGram.bpPhiWeights_nonneg
    (s : ℕ → ℝ) (m : ℕ)
    (hmono : ∀ i : ℕ, i < m → s m ≤ s i) :
    ∀ i, 0 ≤ bpPhiWeights s m i := by sorry
