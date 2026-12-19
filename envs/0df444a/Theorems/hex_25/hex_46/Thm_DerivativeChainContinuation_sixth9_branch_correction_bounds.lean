-- Prove2me | Theorems.hex_25.hex_46.Thm_DerivativeChainContinuation_sixth9_branch_correction_bounds
-- name    : DerivativeChainContinuation.sixth9_branch_correction_bounds
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T14:23:43.282306+00:00
-- url     : https://prove2.me/theorems/25461038-1d11-4cb4-af31-b1ded2ff2f99
-- title:
--   Signed branch correction bounds for sixth-power row 9
-- statement:
--   For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $i\in I_{3}$, $z\in \mathbb C$. Assume
--
--   $$
--   \begin{aligned}
--   &\left(0 < \operatorname{Re}\left(z\right)\right)\\
--   &\left(0 < \operatorname{Im}\left(z\right)\right)\\
--   &\left(\frac{3}{5} \le \left(\operatorname{Re}\left(z\right)\right)^{2}\right)
--   \end{aligned}
--   $$
--
--   Then
--
--   $$
--   \left(\left(\left|\frac{\operatorname{Re}\left(\operatorname{sixth9Remainder}\!\left(i, z\right)\right)}{\operatorname{Re}\left(z\right)}\right| \le \operatorname{sixth9CorrectionBudget}\!\left(i\right)\right) \land \left(\left|\frac{\operatorname{Im}\left(\operatorname{sixth9Remainder}\!\left(i, z\right)\right)}{\operatorname{Im}\left(z\right)}\right| \le \operatorname{sixth9CorrectionBudget}\!\left(i\right)\right)\right)
--   $$
--
--   The named functions `DerivativeChainContinuation.sixth9CorrectionBudget`, `DerivativeChainContinuation.sixth9Remainder` retain their exact imported definitions. Combine the earlier exact coefficient estimates and analytic inequalities on the displayed domain. The proof retains the specified coefficient tables, radii, signs, and rational constants rather than replacing them by numerical approximations.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9Bounds.lean, lines 26-42, SHA-256 944471c364ad4f8594fff6bd044a9751a2016d7000f1ed4ce4fed6ca75e5c29b. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Definitions.hex_00.hex_42.Def_DerivativeChainContinuation_Sixth9CertifiedGraphs
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Polynomial DerivativeChainPrivate MeasureTheory Set Filter
namespace DerivativeChainContinuation
end DerivativeChainContinuation
open DerivativeChainContinuation
open scoped Topology BigOperators

theorem DerivativeChainContinuation.sixth9_branch_correction_bounds (i : Fin 3) (z : ℂ)
    (hx : 0<z.re) (hy : 0<z.im) (hX : 3/5≤z.re^2) :
    |(sixth9Remainder i z).re/z.re|≤ sixth9CorrectionBudget i ∧
      |(sixth9Remainder i z).im/z.im|≤ sixth9CorrectionBudget i := by sorry
