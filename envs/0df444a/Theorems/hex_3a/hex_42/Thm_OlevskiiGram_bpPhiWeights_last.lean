-- Prove2me | Theorems.hex_3a.hex_42.Thm_OlevskiiGram_bpPhiWeights_last
-- name    : OlevskiiGram.bpPhiWeights_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:34:21.150885+00:00
-- url     : https://prove2.me/theorems/3a42b114-4e60-55e3-b60d-1a55707f2cd2
-- title:
--   Olevskii Gram: bp Phi Weights last
-- statement:
--   The last coefficient in `bpPhiWeights` is zero.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L274-L276
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L274-L276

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

theorem OlevskiiGram.bpPhiWeights_last (s : ℕ → ℝ) (m : ℕ) :
    bpPhiWeights s m ⟨m, Nat.lt_succ_self m⟩ = 0 := by sorry
