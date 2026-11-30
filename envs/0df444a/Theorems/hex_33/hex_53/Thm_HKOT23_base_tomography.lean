-- Prove2me | Theorems.hex_33.hex_53.Thm_HKOT23_base_tomography
-- name    : HKOT23.base_tomography
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-11-27T11:58:04.70648+00:00
-- url     : https://prove2.me/theorems/3353330b-e6c6-5dbe-8157-ccc9fe155033
-- title:
--   Theorem 2.1 — base unitary tomography
-- statement:
--   In the accuracy/confidence regime $0<\varepsilon\le1$, $0<\eta\le1/2$, one fixed adaptive procedure on one logical $d$-dimensional register estimates every unknown unitary within phase-insensitive operator distance $\varepsilon$, with probability at least $1-\eta$, using at most $$C d^2\varepsilon^{-2}\log(1/\eta)$$ forward uncontrolled calls. No auxiliary qudit is used. The displayed regime makes the logarithmic asymptotic bound uniform.
-- source:
--   Haah et al., https://arxiv.org/pdf/2302.14066v2, Theorem 2.1, PDF p.13

import Definitions.hex_2d.hex_5b.Def_HKOT23_Experiments

set_option autoImplicit false
open QAlgorithms

namespace HKOT23

/-- Theorem 2.1: one logical d-dimensional register, no auxiliary qudit. -/
theorem base_tomography :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d →
      ∀ ε η : ℝ, 0 < ε → ε ≤ 1 → 0 < η → η ≤ 1/2 →
      ∃ P : Experiment d 1 (Unitary d), ∃ ψ : EuclideanSpace ℂ (Register d 1),
        ‖ψ‖=1 ∧ P.ForwardUncontrolled ∧
        (P.queries : ℝ) ≤ C*(d:ℝ)^2/ε^2*Real.log (1/η) ∧
        ∀ U : Unitary d,
          1-η ≤ P.probability U ψ (fun V => phaseOperatorDistance U V ≤ ε) := by sorry

end HKOT23
