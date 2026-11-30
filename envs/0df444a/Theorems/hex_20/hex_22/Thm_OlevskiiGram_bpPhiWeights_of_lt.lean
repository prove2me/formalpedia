-- Prove2me | Theorems.hex_20.hex_22.Thm_OlevskiiGram_bpPhiWeights_of_lt
-- name    : OlevskiiGram.bpPhiWeights_of_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:36:26.894873+00:00
-- url     : https://prove2.me/theorems/2022bb17-a843-5675-b5a9-b4fb27f3dbe6
-- title:
--   Olevskii Gram: bp Phi Weights of lt
-- statement:
--   A coefficient before the last index has the expected spectral-gap value.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L279-L282
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L279-L282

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

theorem OlevskiiGram.bpPhiWeights_of_lt
    (s : ℕ → ℝ) {i m : ℕ} (hi : i < m) :
    bpPhiWeights s m ⟨i, Nat.lt_trans hi (Nat.lt_succ_self m)⟩ = s i - s m := by sorry
