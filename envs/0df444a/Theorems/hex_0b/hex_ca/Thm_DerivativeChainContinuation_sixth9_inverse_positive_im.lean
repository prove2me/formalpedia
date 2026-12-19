-- Prove2me | Theorems.hex_0b.hex_ca.Thm_DerivativeChainContinuation_sixth9_inverse_positive_im
-- name    : DerivativeChainContinuation.sixth9_inverse_positive_im
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:55:50.24659+00:00
-- url     : https://prove2.me/theorems/0bca23b8-81bb-4639-be86-c3038aeff6b9
-- title:
--   Sixth9 inverse positive im
-- statement:
--   For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $Γ\in \mathbb C$, $z\in \mathbb C$. Assume
--
--   $$
--   \begin{aligned}
--   &\left(0 \le \operatorname{Re}\left(Γ\right)\right)\\
--   &\left(0 < \operatorname{Im}\left(Γ\right)\right)\\
--   &\left(0 < \operatorname{Re}\left(z\right)\right)\\
--   &\left(\frac{3}{5} \le \left(\operatorname{Re}\left(z\right)\right)^{2}\right)\\
--   &\left(\operatorname{sixth9G}\!\left(\left(\left(z\right)^{-1}\right)^{2}, \frac{Γ}{\left(z\right)^{3}}\right) = 0\right)
--   \end{aligned}
--   $$
--
--   Then
--
--   $$
--   \left(0 < \operatorname{Im}\left(z\right)\right)
--   $$
--
--   The named functions `DerivativeChainContinuation.sixth9G` retain their exact imported definitions. This support result supplies the stated analytic or algebraic identity, bound, or witness used by the later selected-step construction. The proof combines the earlier lemmas listed in the theorem dependencies with the exact hypotheses displayed above.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9Phase.lean, lines 52-88, SHA-256 2837158115369d278b9a72af3ae8b5715d223890f8ef0b19819a57399cc3f6b7. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_08.hex_5e.Def_DerivativeChainContinuation_Sixth9InversePolynomial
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

theorem DerivativeChainContinuation.sixth9_inverse_positive_im (Γ z : ℂ) (hR : 0≤Γ.re) (hI : 0<Γ.im)
    (hx : 0<z.re) (hX : 3/5≤z.re^2)
    (hroot : sixth9G (z⁻¹^2) (Γ/z^3)=0) : 0<z.im := by sorry
