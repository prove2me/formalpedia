-- Prove2me | Theorems.hex_0b.hex_dd.Thm_SharpPauliEntanglement_Exact_threshold_params
-- name    : SharpPauliEntanglement.Exact.threshold_params
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:53:45.103928+00:00
-- url     : https://prove2.me/theorems/0bdda0f5-b694-5209-bf8a-3080f8c97b96
-- title:
--   Basic properties of the exact threshold parameters $x_\Delta, t_\Delta, z_\Delta$
-- statement:
--   Let $\Delta\ge 2$ be an integer and $b=\Delta-1$. The exact threshold parameters of Theorem 1.1 are
--
--   $$x=\sqrt{b^2+1}-b,\qquad t=x\Big(\frac{1-x}{1+x}\Big)^{b},\qquad z=\operatorname{arctanh}(t).$$
--
--   Then:
--
--   1. $0<x\le\sqrt2-1$ and $2bx=1-x^2$;
--   2. $0<t\le \dfrac{x}{2+x}$;
--   3. $0<z<\dfrac{x}{2}$;
--   4. $\tanh z=t$.
--
--   These elementary facts are used throughout the proof of the separability threshold: the identity $2bx=1-x^2$ characterizes $x$ as the critical fixed point of the tree recursion, and the bound $z<x/2$ (via Bernoulli's inequality) controls the cancellation constants $\alpha=1+x/2$ and $\eta=1/3+x/2$.
--
--   **Formalization Note** The parameters are the platform definitions `criticalX`, `criticalT`, `criticalZ` (with `Real.artanh`).
-- source:
--   Bobak T. Kiani, Sharp universal death of entanglement threshold for Pauli Hamiltonians, STOC 2027 submission #159, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/159.pdf, p. 8 (Eqs. (2.4)-(2.5): 2bx = 1-x^2, 0<x<=sqrt2-1) and p. 12 (Eq. (3.11): t <= x/(2+x), z < x/2)

import Definitions.hex_d6.hex_26.Def_SharpPauliEntanglement_Exact_Polymers

set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open scoped BigOperators
namespace SharpPauliEntanglement.Exact

/-- Kiani, pp. 8 and 12: basic facts on the exact threshold parameters (2.4), (3.11). -/
theorem threshold_params (Δ : ℕ) (hΔ : 2 ≤ Δ) :
    0 < criticalX Δ ∧ criticalX Δ ≤ Real.sqrt 2 - 1 ∧
    2 * ((Δ - 1 : ℕ) : ℝ) * criticalX Δ = 1 - criticalX Δ ^ 2 ∧
    0 < criticalT Δ ∧ criticalT Δ ≤ criticalX Δ / (2 + criticalX Δ) ∧
    0 < criticalZ Δ ∧ criticalZ Δ < criticalX Δ / 2 ∧
    Real.tanh (criticalZ Δ) = criticalT Δ := by sorry

end SharpPauliEntanglement.Exact
