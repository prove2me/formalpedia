-- Prove2me | Theorems.hex_3f.hex_a7.Thm_Auto_aux_caseOne_m1_orientation_zero
-- name    : Auto.aux_caseOne_m1_orientation_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:42:52.533712+00:00
-- url     : https://prove2.me/theorems/3fa7832d-46d3-4ad6-b01f-ee66f41e8e8d
-- title:
--   Auto: aux case One m1 orientation zero
-- statement:
--   The M₁ contribution of an orientation-zero H occurrence.  The two-bump integral is
--   placed in exact `W 1` coordinates using the max-scale output.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3990-L4050
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3990-L4050

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section

theorem Auto.aux_caseOne_m1_orientation_zero (w0 w1 lam t0 t1 : ℝ)
    (hlam : 0 < lam) (ht0 : 0 < t0) (ht1 : 0 < t1) :
    scaledBracketBumpReal 2 lam w0 *
        (∫ p : ℝ, scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p)) ≤
      C_twoBumpEstimate (3 / 2) (3 / 2) *
        scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * lam) (Real.sqrt 2 * w0) *
          scaledBracketBumpReal (3 / 2 : ℝ) ((max t0 t1) / Real.sqrt 2)
            (Real.sqrt 2 * w1) := by sorry
