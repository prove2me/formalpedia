-- Prove2me | Theorems.hex_31.hex_3b.Thm_Auto_aux_caseOne_finite_multiset_integral_bridge
-- name    : Auto.aux_caseOne_finite_multiset_integral_bridge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:21:14.966691+00:00
-- url     : https://prove2.me/theorems/313b5c0c-f5b5-5501-b742-967f7c0bb305
-- title:
--   Auto: aux case One finite multiset integral bridge
-- statement:
--   A finite H-package pointwise bound may be integrated occurrence-by-occurrence.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7047-L7074
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7047-L7074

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

theorem Auto.aux_caseOne_finite_multiset_integral_bridge {α : Type*}
    (P : Multiset α) (C : ℝ) (rho H : ℝ → ℝ) (B : α → ℝ → ℝ)
    (_hC : 0 ≤ C) (hrho : ∀ p, 0 ≤ rho p) (hH : ∀ p, 0 ≤ H p)
    (hbound : ∀ p, H p ≤ C * (P.map fun q => B q p).sum)
    (hint : ∀ q ∈ P, Integrable (fun p : ℝ => rho p * B q p)) :
    (∫ p : ℝ, rho p * H p) ≤
      C * (P.map fun q => ∫ p : ℝ, rho p * B q p).sum := by sorry
