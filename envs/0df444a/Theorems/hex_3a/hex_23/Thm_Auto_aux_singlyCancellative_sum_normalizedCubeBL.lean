-- Prove2me | Theorems.hex_3a.hex_23.Thm_Auto_aux_singlyCancellative_sum_normalizedCubeBL
-- name    : Auto.aux_singlyCancellative_sum_normalizedCubeBL
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:22:06.311117+00:00
-- url     : https://prove2.me/theorems/3a23036f-1699-5c20-867f-6b6fe912225b
-- title:
--   Auto: aux singly Cancellative sum normalized Cube BL
-- statement:
--   The aggregate normalized cube-Brascamp--Lieb estimate for all slice kernels.
--   It is the B² bound used immediately in Proposition
--   `Auto.singlyCancellativeKernel_memW0`, formalized by
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4266-L4282
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4266-L4282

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

theorem Auto.aux_singlyCancellative_sum_normalizedCubeBL (n k J : ℕ) (hk : 1 ≤ k)
    (hkn : k < n) (rho : Fin J → KKernel k) (hrho : ∀ j, MemW0 (rho j))
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    (∑ j, cubeBrascampLiebForm n k hk hkn.le
      (aux_singlyCancellativeSliceKernel k (rho j)) (F ⟨k - 1, by omega⟩)) ≤
      ∑ j, (eLpNorm (rho j) 1 volume).toReal := by sorry
