-- Prove2me | Theorems.hex_12.hex_0c.Thm_Auto_aux_sqrtGaussianDecayKernel_hasDerivAt
-- name    : Auto.aux_sqrtGaussianDecayKernel_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:45:06.761128+00:00
-- url     : https://prove2.me/theorems/120c3deb-1182-5636-b436-62a85d83fdf5
-- title:
--   Auto: aux sqrt Gaussian Decay Kernel has Deriv At
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_bound`, this differentiates the positive Gaussian mixture
--   termwise.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9062-L9099
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9062-L9099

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

theorem Auto.aux_sqrtGaussianDecayKernel_hasDerivAt (x : ℝ) :
    HasDerivAt aux_sqrtGaussianDecayKernel
      (∑' n : ℕ, aux_sqrtGaussianCoefficient n *
        deriv (gaussianRescale (Real.sqrt ((n + 1 : ℕ) : ℝ))) x) x := by sorry
