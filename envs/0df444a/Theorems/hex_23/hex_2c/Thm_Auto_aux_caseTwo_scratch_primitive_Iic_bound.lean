-- Prove2me | Theorems.hex_23.hex_2c.Thm_Auto_aux_caseTwo_scratch_primitive_Iic_bound
-- name    : Auto.aux_caseTwo.scratch_primitive_Iic_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:07:05.1974+00:00
-- url     : https://prove2.me/theorems/232c64b4-64f7-5e22-ad28-e0807ec03457
-- title:
--   aux case Two: scratch primitive Iic bound
-- statement:
--   The aux case Two construction uses the scratch primitive Iic bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8007-L8062
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8007-L8062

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
open Filter Topology Metric
open Auto.aux_caseTwo

theorem Auto.aux_caseTwo.scratch_primitive_Iic_bound
    {rho : ℝ → ℝ} (A s : ℝ) (hA : 0 ≤ A) (hs : 0 < s)
    (hrho : Integrable rho) (hzero : (∫ x : ℝ, rho x) = 0)
    (hdecay : ∀ x : ℝ, |rho x| ≤ A * scaledBracketBump 3 s x) (p : ℝ) :
    |∫ x : ℝ in Set.Iic p, rho x| ≤
      (A / 2) * s * scaledBracketBump 2 s p := by sorry
