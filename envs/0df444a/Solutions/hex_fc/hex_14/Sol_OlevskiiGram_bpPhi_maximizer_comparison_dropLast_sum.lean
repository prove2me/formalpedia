-- Prove2me | solution 1 for OlevskiiGram.bpPhi_maximizer_comparison_dropLast_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:49:23.025789+00:00
-- url     : https://prove2.me/submissions/3379f7b1-8231-4694-abc4-1cbc6eff6aed

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_23.hex_db.Thm_OlevskiiGram_weightedSquareSum_bpPhiWeights
import Theorems.hex_6d.hex_20.Thm_OlevskiiGram_weightedSquareSum_bpPhiWeights_extendByZero
import Theorems.hex_b4.hex_78.Thm_OlevskiiGram_bpPhi_maximizer_comparison_dropLast

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {ι : Type*} [Fintype ι] {m : ℕ}
    (u : ι → Fin (m + 1) → ℝ) (s : ℕ → ℝ)
    {wCur : Fin (m + 1) → ℝ} {wPrev : Fin m → ℝ}
    (hmax : ∀ y : Fin (m + 1) → ℝ, y ∈ constraintPolytope u →
      weightedSquareSum (bpPhiWeights s m) y ≤
        weightedSquareSum (bpPhiWeights s m) wCur)
    (hPrev : wPrev ∈ constraintPolytope (dropLastConstraints u)) :
    (∑ i : Fin m, (s i - s m) * wPrev i ^ 2) ≤
      ∑ i : Fin m, (s i - s m) * wCur i.castSucc ^ 2 := by
  have hcomp :=
    bpPhi_maximizer_comparison_dropLast u s (wCur := wCur) (wPrev := wPrev)
      hmax hPrev
  rwa [weightedSquareSum_bpPhiWeights_extendByZero,
    weightedSquareSum_bpPhiWeights] at hcomp
end OlevskiiGram
