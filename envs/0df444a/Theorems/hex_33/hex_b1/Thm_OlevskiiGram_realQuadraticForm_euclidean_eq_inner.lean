-- Prove2me | Theorems.hex_33.hex_b1.Thm_OlevskiiGram_realQuadraticForm_euclidean_eq_inner
-- name    : OlevskiiGram.realQuadraticForm_euclidean_eq_inner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:12:44.893508+00:00
-- url     : https://prove2.me/theorems/33b17670-9b65-51ca-8ea7-f381fc219773
-- title:
--   Olevskii Gram: real Quadratic Form euclidean eq inner
-- statement:
--   Coordinate quadratic forms are Euclidean inner products against `A.toEuclideanLin`.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L758-L771
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L758-L771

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

theorem OlevskiiGram.realQuadraticForm_euclidean_eq_inner
    {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) :
    realQuadraticForm A (fun i => x i) = inner ℝ x (A.toEuclideanLin x) := by sorry
