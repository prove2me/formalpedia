-- Prove2me | Theorems.hex_22.hex_af.Thm_SanderAblinPeyre2022_prop1_zero
-- name    : SanderAblinPeyre2022.prop1_zero
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T10:30:25.446495+00:00
-- url     : https://prove2.me/theorems/22afb275-70f8-5116-9e5d-70f906b7b658
-- title:
--   Proposition 1, case L = 0
-- statement:
--   Under the hypotheses of Proposition 1 with $\varphi$ independent of $x$ ($L=0$): $\|x_n-x(n/N)\|\le C/(2N)$ for $0\le n\le N$.
-- source:
--   M. E. Sander, P. Ablin, G. Peyre, Do Residual Neural Networks discretize Neural Ordinary Differential Equations?, NeurIPS 2022, arXiv:2205.14612v2, Section 3.1, Proposition 1, case L = 0

import Definitions.hex_a9.hex_0e.Def_SanderAblinPeyre2022_Defs
import Mathlib

namespace SanderAblinPeyre2022
open Set
theorem prop1_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℝ → E} {Dφ : E × ℝ → E × ℝ →L[ℝ] E} {x : ℝ → E} {N : ℕ}
    {C : ℝ} (hN : 0 < N)
    (hLip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u v, ‖φ u s - φ v s‖ ≤ 0 * ‖u - v‖)
    (hφ : ∀ p : E × ℝ, HasFDerivAt (fun q : E × ℝ => φ q.1 q.2) (Dφ p) p)
    (hx : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (φ (x s) s) (Icc 0 1) s)
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ‖Dφ (x s, s) (φ (x s) s, 1)‖ ≤ C) :
    ∀ n ≤ N, ‖euler φ (x 0) N n - x ((n : ℝ) / N)‖ ≤ C / (2 * N) := by sorry
end SanderAblinPeyre2022
