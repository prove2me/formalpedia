-- Prove2me | Theorems.hex_01.hex_98.Thm_Auto_aux_prismPoint_succ_bridge_cast
-- name    : Auto.aux_prismPoint_succ_bridge_cast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:37:49.448472+00:00
-- url     : https://prove2.me/theorems/0198f1f1-1f1d-40ce-813c-578e404f28d3
-- title:
--   Auto: aux prism Point succ bridge cast
-- statement:
--   The literal prism point at level `k+1` is the level-`k` prism point with its
--   new corner scalar inserted into the simplex tail.  This normalized,
--   cast-aware coordinate identity is the finite-dimensional bridge in the A²
--   part of singly-cancellative Cauchy--Schwarz.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L994-L1081
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L994-L1081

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

theorem Auto.aux_prismPoint_succ_bridge_cast (k d : ℕ) (hk : 1 ≤ k)
    (y : RealVector k × RealVector k) (r0 r1 : ℝ) (x : RealVector (d + 1))
    (h : Fin (k + 1) → Fin 2) (i : Fin (d + 1)) :
    prismPoint (n := k + 1 + d) (k := k + 1) (by omega) (by omega)
      (Fin.lastCases r0 (fun l => y.1 l), Fin.lastCases r1 (fun l => y.2 l))
      (aux_newPrismFiber k d x) h (Fin.cast (by omega) i) =
    prismPoint (n := k + 1 + d) (k := k) hk (by omega) y
      (Fin.cons (if h (Fin.last k) = 0 then r0 else r1) (aux_oldPrismTail k d x))
      (fun l => h l.castSucc) (Fin.cast (by omega) i.succ) := by sorry
