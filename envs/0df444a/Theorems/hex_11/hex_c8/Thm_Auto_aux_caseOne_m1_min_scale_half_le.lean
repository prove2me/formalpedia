-- Prove2me | Theorems.hex_11.hex_c8.Thm_Auto_aux_caseOne_m1_min_scale_half_le
-- name    : Auto.aux_caseOne_m1_min_scale_half_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:14:18.577196+00:00
-- url     : https://prove2.me/theorems/11c85a82-df83-5ad5-b283-2d1c8956ae15
-- title:
--   Auto: aux case One m1 min scale half le
-- statement:
--   The Auto construction uses the aux case One m1 min scale half le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6488-L6528
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6488-L6528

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

theorem Auto.aux_caseOne_m1_min_scale_half_le {t lam : ℝ} {h : ℕ}
    (ht : 0 < t) (hlam : 0 < lam)
    (hscale : t / lam ≤ Real.rpow 2 (-(h : ℝ))) (p : ℝ) :
    min 1 (lam⁻¹ * |p|) ≤ Real.rpow 2 (-((h : ℝ) / 2)) *
      Real.sqrt (1 + t⁻¹ * |p|) := by sorry
