-- Prove2me | Theorems.hex_00.hex_f4.Thm_Auto_aux_mean_maxUpTo_lt
-- name    : Auto.aux_mean_maxUpTo_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:57:05.195853+00:00
-- url     : https://prove2.me/theorems/00f465fd-1a0e-4054-84a2-a7fd6f848a36
-- title:
--   Auto: aux mean max Up To lt
-- statement:
--   Bound a finite `aux_maxUpTo` profile strictly from its individual entries.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L16369-L16376
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L16369-L16376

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

theorem Auto.aux_mean_maxUpTo_lt (f : ℕ → ℝ) (N : ℕ) (B : ℝ)
    (h : ∀ n : ℕ, n ≤ N → f n < B) :
    aux_maxUpTo f N < B := by sorry
