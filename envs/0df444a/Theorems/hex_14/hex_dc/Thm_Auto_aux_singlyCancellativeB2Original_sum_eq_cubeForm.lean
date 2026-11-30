-- Prove2me | Theorems.hex_14.hex_dc.Thm_Auto_aux_singlyCancellativeB2Original_sum_eq_cubeForm
-- name    : Auto.aux_singlyCancellativeB2Original_sum_eq_cubeForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:20.852498+00:00
-- url     : https://prove2.me/theorems/14dca845-62f4-542d-b39e-aa4a3bf5e14a
-- title:
--   Auto: aux singly Cancellative B2 Original sum eq cube Form
-- statement:
--   The finite sum of literal B² integrals is the corresponding sum of slice-kernel
--   cube Brascamp--Lieb forms.  This is the aggregate Fubini identity in
--   Proposition `Auto.singlyCancellativeKernel_memW0`, used by
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4669-L4685
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4669-L4685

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

theorem Auto.aux_singlyCancellativeB2Original_sum_eq_cubeForm
    (n k J : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (rho : Fin J → KKernel k) (hrho : ∀ j, MemW0 (rho j))
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    (∑ j : Fin J, ∫ p : (RealVector k × RealVector k) ×
        (ℝ × RealVector (n - k)),
      aux_singlyCancellativeB2OriginalIntegrand n k hk hkn.le (rho j)
        (F ⟨k - 1, by omega⟩) p) =
      ∑ j : Fin J, cubeBrascampLiebForm n k hk hkn.le
        (aux_singlyCancellativeSliceKernel k (rho j))
        (F ⟨k - 1, by omega⟩) := by sorry
