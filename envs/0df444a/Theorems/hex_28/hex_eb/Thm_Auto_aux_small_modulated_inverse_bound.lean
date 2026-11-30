-- Prove2me | Theorems.hex_28.hex_eb.Thm_Auto_aux_small_modulated_inverse_bound
-- name    : Auto.aux_small_modulated_inverse_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:47:27.132122+00:00
-- url     : https://prove2.me/theorems/28ebb25b-bc2b-43b3-adde-0cd41d662b45
-- title:
--   Auto: aux small modulated inverse bound
-- statement:
--   For the small-translation branch of `meanValueBumpEstimate`, inverse-Fourier decay
--   combined with the weighted profile estimate gives a one-sided bracket bound.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L5377-L5466
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L5377-L5466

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

theorem Auto.aux_small_modulated_inverse_bound (N : ℕ) (hN : 1 ≤ N)
    (rhoHat : ℝ → ℂ) (hsupp : tsupport rhoHat ⊆ Set.Icc (-1) 1)
    (hrhoHat : ContDiff ℝ N rhoHat) (z y : ℝ)
    (hsmall : 2 * Real.pi * |y| ≤ 1) :
    ‖FourierTransformInv.fourierInv
        (fun u : ℝ => rhoHat u * ((Real.fourierChar (u * y)).1 - 1)) z‖ ≤
      (2 : ℝ) ^ (N + 1) * (1 + (2 * Real.pi)⁻¹) ^ N *
        aux_maxUpTo
          (fun nu => (2 * Real.pi)⁻¹ ^ nu *
            sSup (Set.range fun xi : ℝ => ‖iteratedDeriv nu rhoHat xi‖)) N *
        (2 * Real.pi * |y|) * bracketBump z ^ N := by sorry
