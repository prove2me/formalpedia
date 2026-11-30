-- Prove2me | Theorems.hex_22.hex_53.Thm_Auto_aux_singlyCancellative_a2CornerProduct
-- name    : Auto.aux_singlyCancellative_a2CornerProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:10:55.357384+00:00
-- url     : https://prove2.me/theorems/2253a19a-986f-43a0-94a2-90b702fdca06
-- title:
--   Auto: aux singly Cancellative a2 Corner Product
-- statement:
--   Auxiliary factorization of the level-`k+1` prism corner product into the two
--   level-`k` products obtained by fixing the new last corner coordinate.  This is
--   the pointwise finite-product identity in the A² calculation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1088-L1148
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1088-L1148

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

theorem Auto.aux_singlyCancellative_a2CornerProduct (k d : ℕ) (hk : 1 ≤ k)
    (F : Fin (k + 1 + d) → RealVector (k + 1 + d) → ℝ)
    (y : RealVector k × RealVector k) (r0 r1 : ℝ) (x : RealVector (d + 1)) :
    (∏ h : Fin (k + 1) → Fin 2, ∏ i : Fin (d + 1),
      F (prismIndex (show 1 ≤ k + 1 by omega) (by omega) (Fin.cast (by omega) i))
        (prismPoint (n := k + 1 + d) (k := k + 1) (by omega) (by omega)
          (Fin.lastCases r0 (fun l => y.1 l), Fin.lastCases r1 (fun l => y.2 l))
          (aux_newPrismFiber k d x) h (Fin.cast (by omega) i))) =
      (∏ h : Fin k → Fin 2, ∏ i : Fin (d + 1),
        F (prismIndex hk (by omega) (Fin.cast (by omega) i.succ))
          (prismPoint (n := k + 1 + d) (k := k) hk (by omega) y
            (Fin.cons r0 (aux_oldPrismTail k d x)) h (Fin.cast (by omega) i.succ))) *
      (∏ h : Fin k → Fin 2, ∏ i : Fin (d + 1),
        F (prismIndex hk (by omega) (Fin.cast (by omega) i.succ))
          (prismPoint (n := k + 1 + d) (k := k) hk (by omega) y
            (Fin.cons r1 (aux_oldPrismTail k d x)) h (Fin.cast (by omega) i.succ))) := by sorry
