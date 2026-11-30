-- Prove2me | Theorems.hex_39.hex_3d.Thm_Auto_aux_singlyCancellativeB2Original_sum_le
-- name    : Auto.aux_singlyCancellativeB2Original_sum_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:21.886135+00:00
-- url     : https://prove2.me/theorems/393d0c55-6f61-509d-a1e9-8ca6ac9476b7
-- title:
--   Auto: aux singly Cancellative B2 Original sum le
-- statement:
--   The aggregate B² estimate in Proposition
--   `Auto.singlyCancellativeKernel_memW0`.  It is the total B² bound used
--   immediately in
--   `singlyCancellativeCauchySchwarz_bound` after the outer Cauchy--Schwarz split.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4693-L4704
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4693-L4704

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

theorem Auto.aux_singlyCancellativeB2Original_sum_le
    (n k J : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (rho : Fin J → KKernel k) (hrho : ∀ j, MemW0 (rho j))
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    (∑ j : Fin J, ∫ p : (RealVector k × RealVector k) ×
        (ℝ × RealVector (n - k)),
      aux_singlyCancellativeB2OriginalIntegrand n k hk hkn.le (rho j)
        (F ⟨k - 1, by omega⟩) p) ≤
      ∑ j : Fin J, (eLpNorm (rho j) 1 volume).toReal := by sorry
