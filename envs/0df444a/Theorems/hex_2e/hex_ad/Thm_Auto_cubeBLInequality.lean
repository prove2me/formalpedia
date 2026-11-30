-- Prove2me | Theorems.hex_2e.hex_ad.Thm_Auto_cubeBLInequality
-- name    : Auto.cubeBLInequality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:16:24.681581+00:00
-- url     : https://prove2.me/theorems/2ead9a1c-9f22-5bf0-968f-3f6b0c2bb295
-- title:
--   Auto: cube BLInequality
-- statement:
--   **Proposition (cube BL inequality).**
--
--   Let $k\in\mathbb{N}$ satisfy $1 \le k\le n$.  Let $L\in W_0(\mathbb{R}^k)$. Then, for all $F\in
--   W_0(\mathbb{R}^n)$ with $\|F\|_{2^{k+\min(n-k,1)}}=1$,
--
--   $$
--      |\Theta_{\rm cube}(k,L)(F)| \le\|L\|_1 .
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2407-L2554
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2407-L2554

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

theorem Auto.cubeBLInequality (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (L : CubeKernel k) (hL : MemW0 L) (F : RealVector n → ℝ) (hF : MemW0 F)
    (hFnorm : eLpNorm F ((2 ^ (k + min (n - k) 1) : ℕ) : ℝ≥0∞) volume = 1) :
    ‖cubeBrascampLiebForm n k hk hkn L F‖ₑ ≤ eLpNorm L 1 volume := by sorry
