-- Prove2me | Theorems.hex_1a.hex_24.Thm_Auto_aux_singlyCancellative_product_split
-- name    : Auto.aux_singlyCancellative_product_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:47:16.590244+00:00
-- url     : https://prove2.me/theorems/1a249466-c6c5-5e6e-bf5d-c1e8000fc7c3
-- title:
--   Auto: aux singly Cancellative product split
-- statement:
--   The split of the prism product into its $i=0$ (`B`) and nonzero (`A`)
--   factors, used before Cauchy--Schwarz in Proposition
--   `Auto.singlyCancellativeKernel_memW0`.
--   It is used by `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3776-L3795
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3776-L3795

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

theorem Auto.aux_singlyCancellative_product_split (n k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (y : RealVector k × RealVector k) (r : ℝ) (x : RealVector (n - k)) :
    (∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
      F (prismIndex hk hkn i) (prismPoint hk hkn y (Fin.cons r x) h i)) =
    aux_singlyCancellativeBProduct n k hk hkn F y x *
      aux_singlyCancellativeAProduct n k hk hkn F y r x := by sorry
