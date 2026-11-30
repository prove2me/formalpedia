-- Prove2me | Theorems.hex_2a.hex_f7.Thm_Auto_aux_mean_maxUpTo_le
-- name    : Auto.aux_mean_maxUpTo_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:01.200716+00:00
-- url     : https://prove2.me/theorems/2af7eff9-4be8-523b-ba35-261d61198cb1
-- title:
--   Auto: aux mean max Up To le
-- statement:
--   Bound a finite `aux_maxUpTo` profile from its individual entries.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15726-L15733
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15726-L15733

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

theorem Auto.aux_mean_maxUpTo_le (f : ℕ → ℝ) (N : ℕ) (B : ℝ)
    (h : ∀ n : ℕ, n ≤ N → f n ≤ B) :
    aux_maxUpTo f N ≤ B := by sorry
