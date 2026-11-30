-- Prove2me | Theorems.hex_40.hex_b1.Thm_Auto_aux_bumpTriangleNat
-- name    : Auto.aux_bumpTriangleNat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:48:45.343334+00:00
-- url     : https://prove2.me/theorems/40b1d69e-af16-4350-a6f2-03af7e0c042c
-- title:
--   Auto: aux bump Triangle Nat
-- statement:
--   Source label `Auto.bump_triangle`; auxiliary for
--    `bump_triangle`, retaining the earlier
--   natural-exponent scalar specialization.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7485-L7583
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7485-L7583

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_bumpTriangleNat (n₀ n₁ : ℕ) {c₀ c₁ u v w s₀ s₁ : ℝ}
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hw : w = c₀ * u + c₁ * v) :
    scaledBracketBump n₀ s₀ u * scaledBracketBump n₁ s₁ v ≤
      aux_C_bumpTriangleNat c₀ c₁ n₀ n₁ *
        (scaledBracketBump n₀ s₀ u * scaledBracketBump n₁ s₁ w +
          scaledBracketBump n₀ s₀ w * scaledBracketBump n₁ s₁ v) := by sorry
