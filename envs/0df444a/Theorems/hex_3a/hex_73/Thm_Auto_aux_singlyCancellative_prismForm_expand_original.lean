-- Prove2me | Theorems.hex_3a.hex_73.Thm_Auto_aux_singlyCancellative_prismForm_expand_original
-- name    : Auto.aux_singlyCancellative_prismForm_expand_original
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:38:52.045901+00:00
-- url     : https://prove2.me/theorems/3a73049c-7dbc-5704-a92e-5d1ff71f9f7c
-- title:
--   Auto: aux singly Cancellative prism Form expand original
-- statement:
--   The singly-cancellative prism form expanded into raw integrals in the original
--   prism coordinates.  This is the first literal Fubini form of the proof of
--   Proposition `Auto.singlyCancellativeKernel_memW0`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3610-L3675
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3610-L3675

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

theorem Auto.aux_singlyCancellative_prismForm_expand_original
    (n k J : ℕ) (hJ : 1 ≤ J) (hk : 1 ≤ k) (hkn : k ≤ n)
    (rho : Fin J → KKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j))
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    prismBrascampLiebForm n k hk hkn (singlyCancellativeKernel k J rho phi)
      (fun i x => F i x) =
      ∑ j, ∫ p : ((RealVector k × RealVector k) × RealVector (n - k + 1)) × ℝ,
        aux_singlyCancellativeOriginalIntegrand n k hk hkn (rho j) (phi j) F p := by sorry
