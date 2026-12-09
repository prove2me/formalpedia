-- Prove2me | Theorems.hex_47.hex_44.Thm_BeyondKappaQLS_lemma_11
-- name    : BeyondKappaQLS.lemma_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:22.915289+00:00
-- url     : https://prove2.me/theorems/474480b6-b967-571a-ac36-2478b65645dc
-- title:
--   Lemma 11 (the Dirichlet kernel: real, $D_d(1)=1$, $\max|D_d|=1$, $g(D_d)=1/d$)
-- statement:
--   For every positive odd integer $d=2m+1$, the Dirichlet kernel $D_d(e^{i\theta})=\frac1d\sum_{k=-m}^me^{ik\theta}$ of Eq. (113) is real valued, and
--   1. $D_d(1)=1$;
--   2. $\max_{\theta\in[-\pi,\pi]}|D_d(e^{i\theta})|=1$ (the maximum is attained);
--   3. $g(D_d)=\max_{\theta\in[-\pi,\pi]}|D_d(e^{i\theta})\sin(\theta/2)|=1/d$ (the maximum is attained).
--
--   Differences from the source:
--   - encoding: positive odd integer d → d = 2m + 1 with m : ℕ; reason: every positive odd integer has this form
--   - encoding: max_{θ∈[−π,π]} … = value → IsGreatest of the image of [−π, π] (attained maximum) and the supremum (circleSup, gval) equal to the value; reason: both the attainment and the value of the max are stated
-- source:
--   Dalzell, Li and Su, arXiv:2607.07691v2, Lemma 11, p. 34

import Mathlib
import Definitions.hex_57.hex_96.Def_BeyondKappaQLS_Dirichlet

set_option autoImplicit false

namespace BeyondKappaQLS

/-- **Lemma 11** (Dirichlet kernel, arXiv:2607.07691v2, p. 34). For every positive odd integer
`d = 2m + 1`, the Dirichlet kernel `D_d` of Eq. (113) is real valued on the unit circle and
1. `D_d(1) = 1`;
2. `max_{θ∈[−π,π]} |D_d(e^{iθ})| = 1` (attained);
3. `g(D_d) = max_{θ∈[−π,π]} |D_d(e^{iθ}) sin(θ/2)| = 1/d` (attained). -/
theorem lemma_11 (m : ℕ) :
    (∀ θ : ℝ, (dirichletFn m (Complex.exp (θ * Complex.I))).im = 0) ∧
    dirichletFn m 1 = 1 ∧
    IsGreatest ((fun θ : ℝ => ‖dirichletFn m (Complex.exp (θ * Complex.I))‖) ''
      Set.Icc (-Real.pi) Real.pi) 1 ∧
    circleSup (dirichletFn m) = 1 ∧
    IsGreatest ((fun θ : ℝ => ‖dirichletFn m (Complex.exp (θ * Complex.I))‖ *
      |Real.sin (θ / 2)|) '' Set.Icc (-Real.pi) Real.pi) (1 / (2 * m + 1)) ∧
    gval (dirichletFn m) = 1 / (2 * m + 1) := by sorry

end BeyondKappaQLS
