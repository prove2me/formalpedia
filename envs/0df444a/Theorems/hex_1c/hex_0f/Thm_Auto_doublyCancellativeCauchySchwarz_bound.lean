-- Prove2me | Theorems.hex_1c.hex_0f.Thm_Auto_doublyCancellativeCauchySchwarz_bound
-- name    : Auto.doublyCancellativeCauchySchwarz_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:41:58.478985+00:00
-- url     : https://prove2.me/theorems/1c0f6131-19f3-40b1-8e63-54f2412219f1
-- title:
--   Auto: doubly Cancellative Cauchy Schwarz bound
-- statement:
--   **Proposition (doubly cancellative Cauchy-Schwarz, $k=n-1$).**
--
--   Let $J\ge 1$ be an integer. For $(\rho_j)_{j\in[J)}\subset W_0(\mathbb{R}^n)$ and
--   $(\phi_j)_{j\in [J)}\subset W_0(\mathbb{R})$ define for $u\in \mathbb{R}^n$,
--
--   $$
--   K(u)=\sum_{j\in [J)}\int_{\mathbb{R}^2} \rho_j(u_{[n-1)}, u_{n-1}-r-s) \phi_j(r) \phi_j(s) \, ds
--       dr\, .
--   $$
--
--   Then $K\in W_0(\mathbb{R}^n)$.
--   For $u\in\mathbb{R}^{n+1}$ let
--
--   $$
--   \tilde{K}(u)=\sum_{j\in [J)}\int_\mathbb{R} |\rho_j|(u_{[n-1)}, u_{n}-q) \phi_j(u_{n-1}+q) \phi_j(q)
--       \, dq\, .
--   $$
--
--   Then $\tilde{K}\in W_0(\mathbb{R}^{n+1})$ and for all $\mathbf{F}\in\mathfrak{F}$,
--
--   $$
--   |\Theta_{n-1}(K)(\mathbf{F})| \le \sup_{\mathbf{\tilde{F}}\in\mathfrak{F}}
--       |\Theta_{n}(\tilde{K})(\mathbf{\tilde{F}})|.
--   $$
--
--   See also `Auto.doublyCancellativeKernel_memW0`,
--   `Auto.doublyCancellativeLift_memW0`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9139-L9158
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9139-L9158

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

theorem Auto.doublyCancellativeCauchySchwarz_bound
    (n J : ℕ) (hn : 2 ≤ n) (hJ : 1 ≤ J)
    (rho : Fin J → KKernel (n - 1)) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j))
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    |prismBrascampLiebForm n (n - 1) (by omega) (by omega)
      (doublyCancellativeKernel n J rho phi) (fun i x => F i x)| ≤
      sSup (Set.range (fun G : NormalizedFunctionTuple n =>
        |prismBrascampLiebForm n n (by omega) le_rfl
          (doublyCancellativeLift n J (by omega) rho phi)
          (fun i x => G.1 i x)|)) := by sorry
