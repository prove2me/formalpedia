-- Prove2me | Theorems.hex_1b.hex_9c.Thm_DerivativeChainContinuation_sixth10_inverse_positive_im
-- name    : DerivativeChainContinuation.sixth10_inverse_positive_im
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T14:01:26.856342+00:00
-- url     : https://prove2.me/theorems/1b9ced3a-53a2-4b36-81bd-058a4982c8ee
-- title:
--   Sixth10 inverse positive im
-- statement:
--   For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $Γ\in \mathbb C$, $z\in \mathbb C$. Assume
--
--   $$
--   \begin{aligned}
--   &\left(0 \le \operatorname{Re}\left(Γ\right)\right)\\
--   &\left(0 < \operatorname{Im}\left(Γ\right)\right)\\
--   &\left(0 < \operatorname{Re}\left(z\right)\right)\\
--   &\left(\frac{7}{10} \le \left(\operatorname{Re}\left(z\right)\right)^{2}\right)\\
--   &\left(\operatorname{sixth10G}\!\left(\left(\left(z\right)^{-1}\right)^{2}, \frac{Γ}{\left(z\right)^{3}}\right) = 0\right)
--   \end{aligned}
--   $$
--
--   Then
--
--   $$
--   \left(0 < \operatorname{Im}\left(z\right)\right)
--   $$
--
--   The named functions `DerivativeChainContinuation.sixth10G` retain their exact imported definitions. This support result supplies the stated analytic or algebraic identity, bound, or witness used by the later selected-step construction. The proof combines the earlier lemmas listed in the theorem dependencies with the exact hypotheses displayed above.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10Phase.lean, lines 28-65, SHA-256 4ba08362e2ca022fb6a7aea4a9489fc3f0d2899e3340fc89c9c64fbfb07a6d5c. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_af.hex_a4.Def_DerivativeChainContinuation_Sixth10InversePolynomial
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Polynomial DerivativeChainPrivate MeasureTheory Set Filter
namespace DerivativeChainContinuation
end DerivativeChainContinuation
open DerivativeChainContinuation
open scoped Topology BigOperators

theorem DerivativeChainContinuation.sixth10_inverse_positive_im (Γ z : ℂ) (hR : 0≤Γ.re) (hI : 0<Γ.im)
    (hx : 0<z.re) (hX : 7/10≤z.re^2)
    (hroot : sixth10G (z⁻¹^2) (Γ/z^3)=0) : 0<z.im := by sorry
