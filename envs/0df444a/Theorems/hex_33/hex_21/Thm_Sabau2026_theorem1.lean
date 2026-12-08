-- Prove2me | Theorems.hex_33.hex_21.Thm_Sabau2026_theorem1
-- name    : Sabau2026.theorem1
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T07:35:40.427821+00:00
-- url     : https://prove2.me/theorems/3321176a-9118-5e17-93ce-153fd237f9b6
-- title:
--   Theorem 1: an attracting periodic orbit
-- statement:
--   There is a periodic solution $\gamma$ of $\dot x=-x+[Wx+d]_+$ with minimal period $T\in[1.88062,1.88064]$, lying in $\mathbb R^3_{\ge0}$, crossing $\Sigma=\{(Wx+d)_1=0\}$ upward at a point at Euclidean distance greater than $0.3$ from $x^*$, and orbitally asymptotically stable.
-- source:
--   S. Sabau, A counterexample to a conjecture on the global exponential stability of linear-threshold networks, arXiv:2612.10134v1 (2026), Theorem 1

import Definitions.hex_71.hex_b4.Def_Sabau2026_Defs
import Mathlib

namespace Sabau2026

open Matrix in
theorem theorem1 :
    ∃ (γ : ℝ → Fin 3 → ℝ) (T : ℝ), (1.88062 : ℝ) ≤ T ∧ T ≤ 1.88064 ∧
      (∀ t, HasDerivAt γ (field W0 d0 (γ t)) t) ∧
      (∀ t, γ (t + T) = γ t) ∧
      (∀ s, 0 < s → s < T → γ s ≠ γ 0) ∧
      (∀ t, 0 ≤ γ t) ∧
      (∃ t₀, (W0 *ᵥ γ t₀ + d0) 0 = 0 ∧ 0 < (W0 *ᵥ field W0 d0 (γ t₀)) 0 ∧
        (0.3 : ℝ) < euclid (γ t₀) xstar) ∧
      IsOrbitallyAsymptoticallyStable W0 d0 (Set.range γ) := by sorry

end Sabau2026
