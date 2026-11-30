-- Prove2me | Theorems.hex_29.hex_94.Thm_Auto_aux_tsupport_iteratedDeriv_subset
-- name    : Auto.aux_tsupport_iteratedDeriv_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:43:56.079054+00:00
-- url     : https://prove2.me/theorems/2994d2ce-0aba-573c-8d74-d623ff3238d9
-- title:
--   Auto: aux tsupport iterated Deriv subset
-- statement:
--   For `Auto.smoothDecay2`, iterated derivatives have topological
--    support contained in
--   the topological support of the original function.  This lets `smoothDecay2` use a common
--   support-measure factor.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4085-L4091
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4085-L4091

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

theorem Auto.aux_tsupport_iteratedDeriv_subset (zeta : ℝ → ℂ) (n : ℕ) :
    tsupport (iteratedDeriv n zeta) ⊆ tsupport zeta := by sorry
