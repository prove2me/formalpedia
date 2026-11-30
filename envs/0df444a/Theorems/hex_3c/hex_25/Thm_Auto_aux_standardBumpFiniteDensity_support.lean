-- Prove2me | Theorems.hex_3c.hex_25.Thm_Auto_aux_standardBumpFiniteDensity_support
-- name    : Auto.aux_standardBumpFiniteDensity_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:44:03.801502+00:00
-- url     : https://prove2.me/theorems/3c2593c4-981b-5128-b4b3-8c8999851f1e
-- title:
--   Auto: aux standard Bump Finite Density support
-- statement:
--   For `Auto.standardBumpProperties`, this tracks the support of
--    each finite physical-side
--   density.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1261-L1287
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1261-L1287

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

theorem Auto.aux_standardBumpFiniteDensity_support (n : ℕ) :
    Function.support (aux_standardBumpFiniteDensity n) ⊆
      Set.Icc (-(3 / 4 : ℝ) - aux_standardBumpRadiusSum n)
        (3 / 4 + aux_standardBumpRadiusSum n) := by sorry
