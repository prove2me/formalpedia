-- Prove2me | Theorems.hex_0a.hex_0a.Thm_Auto_aux_intervalDifferenceQuotient_le_of_lipschitz
-- name    : Auto.aux_intervalDifferenceQuotient_le_of_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:10:03.88692+00:00
-- url     : https://prove2.me/theorems/0a0a0943-87fe-4012-ac37-25da1630ce8d
-- title:
--   Auto: aux interval Difference Quotient le of lipschitz
-- statement:
--   For `Auto.standardBumpProperties`, this auxiliary shows that a
--    symmetric interval
--   difference quotient does not enlarge a Lipschitz bound.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L962-L974
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L962-L974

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

theorem Auto.aux_intervalDifferenceQuotient_le_of_lipschitz (f : ℝ → ℝ) (L r x : ℝ)
    (hr : 0 < r) (hLip : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|) :
    |(f (x + r) - f (x - r)) / (2 * r)| ≤ L := by sorry
