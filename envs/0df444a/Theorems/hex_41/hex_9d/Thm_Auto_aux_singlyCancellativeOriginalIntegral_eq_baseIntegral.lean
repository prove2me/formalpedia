-- Prove2me | Theorems.hex_41.hex_9d.Thm_Auto_aux_singlyCancellativeOriginalIntegral_eq_baseIntegral
-- name    : Auto.aux_singlyCancellativeOriginalIntegral_eq_baseIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:17:26.432703+00:00
-- url     : https://prove2.me/theorems/419deea5-68ca-573d-93e3-3b2eeea910fa
-- title:
--   Auto: aux singly Cancellative Original Integral eq base Integral
-- statement:
--   The integral-level base coordinate substitution.  The measurability hypothesis
--   is explicit because the map is a raw map rather than packaged as a measurable
--   equivalence.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3826-L3858
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3826-L3858

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_singlyCancellativeOriginalIntegral_eq_baseIntegral (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (rho : KKernel k) (phi : ℝ → ℝ)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hmeas : AEStronglyMeasurable
      (aux_singlyCancellativeOriginalIntegrand n k hk hkn rho phi F) volume) :
    (∫ p : ((RealVector k × RealVector k) × RealVector (n - k + 1)) × ℝ,
      aux_singlyCancellativeOriginalIntegrand n k hk hkn rho phi F p) =
    ∫ p : (RealVector k × RealVector k) × (ℝ × (ℝ × RealVector (n - k))),
      aux_singlyCancellativeBaseIntegrand n k hk hkn rho phi F p := by sorry
