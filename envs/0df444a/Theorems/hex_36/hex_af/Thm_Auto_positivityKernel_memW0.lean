-- Prove2me | Theorems.hex_36.hex_af.Thm_Auto_positivityKernel_memW0
-- name    : Auto.positivityKernel_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:12:19.001949+00:00
-- url     : https://prove2.me/theorems/36afab99-91c3-5609-af2c-c8c0547d61ce
-- title:
--   Auto: positivity Kernel mem W0
-- statement:
--   **Proposition (Positivity).**
--
--   Let $1\le k\le n-1$. Let $\rho\in W_0(\mathbb{R}^{k+1})$ be non-negative and
--   $\phi\in W_0(\mathbb{R})$. Set for $u\in\mathbb{R}^{k+2}$ and $i\in [k+1)$
--
--   $$
--       K(u)=\int_\mathbb{R} \rho(u_{[k+1)\setminus i}, u_{k+1}-q) \phi(u_{i}+q) \phi(q) \, dq\, .
--   $$
--
--   Then $K\in W_0(\mathbb{R}^{k+2})$ and for all $\mathbf{F}\in\mathfrak{F}$
--
--   $$
--       \Theta_{k+1}(K)(\mathbf{F})\ge 0\, .
--   $$
--
--   See also `Auto.positivityKernel_nonnegative`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9357-L9361
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9357-L9361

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

theorem Auto.positivityKernel_memW0 (n k : ℕ) (_hk : 1 ≤ k) (_hkn : k + 1 ≤ n)
    (rho : KKernel k) (hrho : MemW0 rho) (_hrho_nonneg : ∀ u, 0 ≤ rho u)
    (phi : ℝ → ℝ) (hphi : MemW0 phi) (i : Fin (k + 1)) :
    MemW0 (positivityKernel k rho phi i) := by sorry
