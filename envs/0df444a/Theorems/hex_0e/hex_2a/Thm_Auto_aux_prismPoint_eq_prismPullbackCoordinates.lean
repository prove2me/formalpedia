-- Prove2me | Theorems.hex_0e.hex_2a.Thm_Auto_aux_prismPoint_eq_prismPullbackCoordinates
-- name    : Auto.aux_prismPoint_eq_prismPullbackCoordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:09:21.967345+00:00
-- url     : https://prove2.me/theorems/0e2ab7e8-75c1-5d08-96b8-9b147b34eeb4
-- title:
--   Auto: aux prism Point eq prism Pullback Coordinates
-- statement:
--   Under the global prism substitution, each manuscript factor is its affine
--   pullback $\pi_{h,i}$.  This identifies the integrand with the Hölder product.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1921-L1943
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1921-L1943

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

theorem Auto.aux_prismPoint_eq_prismPullbackCoordinates (n k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) (u : RealVector k) (s : ℝ) (z : RealVector n)
    (h : Fin k → Fin 2) (i : Fin (n - k + 1)) :
    prismPoint hk hkn (aux_prismCoordinates n k hkn (u, (s, z))).1
      (aux_prismCoordinates n k hkn (u, (s, z))).2 h i =
        aux_prismPullback n k hkn h i u s z := by sorry
