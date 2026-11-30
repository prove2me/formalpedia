-- Prove2me | Theorems.hex_2b.hex_1f.Thm_Auto_aux_singlyCancellativeA2_integral_cornerProduct
-- name    : Auto.aux_singlyCancellativeA2_integral_cornerProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:50.108854+00:00
-- url     : https://prove2.me/theorems/2b1f2ae7-38dc-45cd-b7e0-a01a32a11e43
-- title:
--   Auto: aux singly Cancellative A2 integral corner Product
-- statement:
--   The raw normalized A² integral equality.  The measure-preserving coordinate
--   map and the corner-product factorization transport any remaining target
--   factor unchanged; this is used immediately in
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5306-L5335
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5306-L5335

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

theorem Auto.aux_singlyCancellativeA2_integral_cornerProduct (k d : ℕ) (hk : 1 ≤ k)
    (F : Fin (k + 1 + d) → RealVector (k + 1 + d) → ℝ)
    (G : aux_singlyCancellativeA2Target k d → ℝ) :
    (∫ p : aux_singlyCancellativeA2GroupedSource k d,
      G (aux_singlyCancellativeA2CoordinatesGrouped k d p) *
        aux_singlyCancellativeA2SourceCornerProduct k d hk F p) =
      ∫ z : aux_singlyCancellativeA2Target k d,
        G z * aux_singlyCancellativeA2TargetCornerProduct k d F z := by sorry
