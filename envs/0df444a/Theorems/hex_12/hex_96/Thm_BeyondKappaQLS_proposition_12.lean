-- Prove2me | Theorems.hex_12.hex_96.Thm_BeyondKappaQLS_proposition_12
-- name    : BeyondKappaQLS.proposition_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:22.101788+00:00
-- url     : https://prove2.me/theorems/12968210-f31d-5f2a-9d77-1539420bff96
-- title:
--   Proposition 12 (optimality of the Dirichlet kernel: $g(f)\ge1/d$)
-- statement:
--   Let $d=2m+1$ be a positive odd integer and $f(e^{i\theta})=\sum_{k=-m}^mc_ke^{ik\theta}$ with complex coefficients $c_k$ and $f(1)=1$. Then $g(f)=\max_{\theta\in[-\pi,\pi]}|f(e^{i\theta})\sin(\theta/2)|\ge1/d$.
--
--   Differences from the source:
--   - encoding: positive odd integer d = 2m + 1 → m : ℕ; reason: the same
--   - encoding: coefficients c_k, −m ≤ k ≤ m → c : ℤ → ℂ, of which only −m ≤ k ≤ m enter f; reason: the same polynomials
--   - reading: g(f) = max_θ … → supremum over θ ∈ [−π, π]; reason: f is continuous, so the supremum is the attained max
-- source:
--   Dalzell, Li and Su, arXiv:2607.07691v2, Proposition 12, p. 34

import Mathlib
import Definitions.hex_57.hex_96.Def_BeyondKappaQLS_Dirichlet

set_option autoImplicit false

namespace BeyondKappaQLS

/-- **Proposition 12** (optimality of the Dirichlet kernel, arXiv:2607.07691v2, p. 34). Let
`d = 2m + 1` be a positive odd integer and `f(e^{iθ}) = Σ_{k=−m}^{m} c_k e^{ikθ}` with complex
coefficients and `f(1) = 1`. Then `g(f) = max_{θ∈[−π,π]} |f(e^{iθ}) sin(θ/2)| ≥ 1/d`. -/
theorem proposition_12 (m : ℕ) (c : ℤ → ℂ) (h1 : laurentPoly m c 1 = 1) :
    1 / (2 * m + 1 : ℝ) ≤ gval (laurentPoly m c) := by sorry

end BeyondKappaQLS
