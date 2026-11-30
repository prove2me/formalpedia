-- Prove2me | Theorems.hex_22.hex_a1.Thm_Auto_aux_smoothDecay2_pointwise
-- name    : Auto.aux_smoothDecay2_pointwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:56:13.780933+00:00
-- url     : https://prove2.me/theorems/22a1e8a4-5929-52c9-8e84-c64e69dbde3f
-- title:
--   Auto: aux smooth Decay2 pointwise
-- statement:
--   For `Auto.meanValueBumpEstimate` and `meanValueBumpEstimate`,
--    this is the
--   pointwise part of `smoothDecay2` at every positive derivative order. It supplies the
--   case `N = 1`, for which the Wiener-space conclusion of `smoothDecay2` is unavailable.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L5252-L5371
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L5252-L5371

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

theorem Auto.aux_smoothDecay2_pointwise (N : ℕ) (hN : 1 ≤ N) (zeta : ℝ → ℂ)
    (hzeta : ContDiff ℝ N zeta) (hzetaSupport : HasCompactSupport zeta) :
    ∀ x : ℝ, ‖FourierTransformInv.fourierInv zeta x‖ ≤
      C_smoothDecay2 N *
        max (sSup (Set.range fun xi : ℝ => ‖zeta xi‖))
          ((2 * Real.pi)⁻¹ ^ N *
            sSup (Set.range fun xi : ℝ => ‖iteratedDeriv N zeta xi‖)) *
        (volume (tsupport zeta)).toReal * bracketBump x ^ N := by sorry
