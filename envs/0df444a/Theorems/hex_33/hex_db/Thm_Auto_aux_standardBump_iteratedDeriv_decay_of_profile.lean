-- Prove2me | Theorems.hex_33.hex_db.Thm_Auto_aux_standardBump_iteratedDeriv_decay_of_profile
-- name    : Auto.aux_standardBump_iteratedDeriv_decay_of_profile
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:47:29.340063+00:00
-- url     : https://prove2.me/theorems/33db500e-a6be-46a7-8605-b38557fbc9e0
-- title:
--   Auto: aux standard Bump iterated Deriv decay of profile
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   converts the sharp compactly-supported Fourier derivative profile into the manuscript's physical
--   iterated-derivative decay, including the orders $N=0$ and $N=1$.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L5664-L5758
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L5664-L5758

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

theorem Auto.aux_standardBump_iteratedDeriv_decay_of_profile (m N : ℕ)
    (hcont : ContDiff ℝ N
      (fun xi : ℝ => (2 * Real.pi * Complex.I * (xi : ℂ)) ^ m *
        FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) xi))
    (hprofile : ∀ k : ℕ, k ≤ N → ∀ xi : ℝ,
      ‖iteratedDeriv k
        (fun u : ℝ => (2 * Real.pi * Complex.I * (u : ℂ)) ^ m *
          FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) u) xi‖ ≤
        C_standardBumpPropertiesTilde m N) (x : ℝ) :
    ‖iteratedDeriv m (fun x : ℝ => (standardBump x : ℂ)) x‖ ≤
      C_standardBumpProperties m N * bracketBump x ^ N := by sorry
