-- Prove2me | Theorems.hex_07.hex_b1.Thm_Auto_aux_prismPoint_eq_prismPullback
-- name    : Auto.aux_prismPoint_eq_prismPullback
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:09:37.206765+00:00
-- url     : https://prove2.me/theorems/07b1ff1d-6391-5aa2-8117-498da4ba9547
-- title:
--   Auto: aux prism Point eq prism Pullback
-- statement:
--   The literal formula identifying the prism points with the maps $\pi_{h,i}$.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L942-L948
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L942-L948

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

theorem Auto.aux_prismPoint_eq_prismPullback (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (a : RealVector k) (t : RealVector (n - k)) (u : RealVector k) (s : ℝ)
    (h : Fin k → Fin 2) (i : Fin (n - k + 1)) :
    prismPoint hk hkn (a, a + u) (aux_prismFiber s a t) h i =
      aux_prismPullback n k hkn h i u s (concatVector n k hkn a t) := by sorry
