-- Prove2me | Theorems.hex_39.hex_0c.Thm_Auto_aux_gaussianDomination_one_term_bound
-- name    : Auto.aux_gaussianDomination_one_term_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:48:15.250023+00:00
-- url     : https://prove2.me/theorems/390ce6d5-a27a-488b-b18c-16dc2327e655
-- title:
--   Auto: aux gaussian Domination one term bound
-- statement:
--   For `Auto.gaussianDomination` and `gaussianDomination`, this
--    shows that the single
--   dyadic summand selected from the size of the input dominates the bracket bump.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6549-L6609
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6549-L6609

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

theorem Auto.aux_gaussianDomination_one_term_bound (N s x : ℝ) (hN : 1 < N) (hs : 0 < s)
    (m : ℕ) (hupper : |s⁻¹ * x| ≤ (2 : ℝ) ^ m)
    (hbranch : m = 0 ∨ (2 : ℝ) ^ (m - 1) < |s⁻¹ * x|) :
    scaledBracketBumpReal N s x ≤
      Real.exp Real.pi * Real.rpow 2 N *
        (Real.rpow 2 ((1 - N) * (m : ℝ)) * gaussianRescale ((2 : ℝ) ^ m * s) x) := by sorry
