-- Prove2me | Theorems.hex_45.hex_b4.Thm_DerivativeChainShadow_forward_chain_one_side_disk_bound
-- name    : DerivativeChainShadow.forward_chain_one_side_disk_bound
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:43:26.976205+00:00
-- url     : https://prove2.me/theorems/45b484f3-023e-5cad-8264-91d2ed763ecc
-- title:
--   A 10R/3 bound for one-sided forward paths in a disk
-- statement:
--   Let $z_0,\dots,z_n\in\mathbb C$ and let $e$ be a unit complex number. Put $v_i=e(z_{i+1}-z_i)$ and assume $\operatorname{Re}v_i\ge0$ for all $i$ (a *forward* path).
--
--   **Claim.** Suppose also that the $\operatorname{Im}v_i$ are all $\ge0$ or all $\le0$, and that $|z_i-o|\le R$ for all $i$. Then
--   $$\sum_{i<n}|z_{i+1}-z_i|\le\frac{10}3R .$$
-- source:
--   Derivative-chain formalization, Lean module ForwardHalfAngleCorollaries (October 2026).

import Mathlib
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
set_option autoImplicit false
namespace DerivativeChainShadow
end DerivativeChainShadow

set_option autoImplicit false
open scoped BigOperators
open DerivativeChainShadow

theorem DerivativeChainShadow.forward_chain_one_side_disk_bound {n : ℕ} (z : Fin (n + 1) → ℂ)
    (e : ℂ) (he : ‖e‖ = 1) (o : ℂ) (R : ℝ)
    (hdisk : ∀ i, ‖z i - o‖ ≤ R)
    (hf : ∀ i : Fin n, 0 ≤ (e * (z i.succ - z i.castSucc)).re)
    (hside : (∀ i : Fin n, 0 ≤ (e * (z i.succ - z i.castSucc)).im) ∨
      (∀ i : Fin n, (e * (z i.succ - z i.castSucc)).im ≤ 0)) :
    DerivativeChainPrivate.chainCost z ≤ (10 / 3 : ℝ) * R := by sorry
