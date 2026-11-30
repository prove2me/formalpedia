-- Prove2me | Theorems.hex_10.hex_ee.Thm_Auto_caseOne_distance_sqrt_lam_inv_sqrt_max
-- name    : Auto.caseOne_distance_sqrt_lam_inv_sqrt_max
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:51:45.60151+00:00
-- url     : https://prove2.me/theorems/10eefd4e-2c02-5744-ad33-5f0dff9a0c8c
-- title:
--   Auto: case One distance sqrt lam inv sqrt max
-- statement:
--   The M₁ slot made from `λ` and the maximum of two H scales obeys the same budget.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5179-L5240
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5179-L5240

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

theorem Auto.caseOne_distance_sqrt_lam_inv_sqrt_max {a q₀ q₁ lam : ℤ → ℝ} {d h : ℕ}
    (hq₀ : WithinSequenceDistance a q₀ d) (hq₁ : WithinSequenceDistance a q₁ d)
    (hlam : WithinSequenceDistance a lam (d + h)) (hlam_mem : SpacedSequence lam)
    (hone : 1 ≤ h) :
    SequenceDistance (fun j => Real.sqrt 2 * lam j)
      (fun j => (Real.sqrt 2)⁻¹ * max (q₀ j) (q₁ j)) ≤
      ((2 * (d + h) : ℕ) : WithTop ℕ) := by sorry
