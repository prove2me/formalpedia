-- Prove2me | Theorems.hex_3b.hex_4d.Thm_ImpulseGames_Verification_step_generic_eq
-- name    : ImpulseGames.Verification.step_generic_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:01:46.393355+00:00
-- url     : https://prove2.me/theorems/3b4d2ac2-d6ba-598d-9d7a-211b7bb8bc39
-- title:
--   Theorem 3.3, Step 2 for either player: $V_i(x)=J^i(x;\varphi_1^*,\varphi_2^*)$
-- statement:
--   Let all the standing assumptions of Section 2 hold, and let $V_1,V_2$ and $\delta_1,\delta_2$ satisfy the hypotheses of Theorem 3.3: (3.1) with continuous $\delta_i$, the QVI system (3.3a)-(3.3d), the regularity conditions (ii) and (iii). Let $x\in S$ and let $\varphi_i^*=(\mathcal D_i,\delta_i)$, $i=1,2$, be the candidate equilibrium strategies.
--
--   For every realization $Y$ witnessing that $(\varphi_1^*,\varphi_2^*)$ is $x$-admissible and for each player $i\in\{1,2\}$,
--
--   $$V_i(x)=J^i(x;\varphi_1^*,\varphi_2^*).$$
--
--   This is Step 2 of the proof of Theorem 3.3 (for $i=1$) and its symmetric counterpart (for $i=2$): all inequalities of Step 1 become equalities because between interventions the state stays in $\mathcal D_1\cap\mathcal D_2$, where $\mathcal AV_i-\rho_iV_i+f_i=0$, and each player intervenes only where $\mathcal M_iV_i=V_i$.
-- source:
--   Aïd, Basei, Callegaro, Campi, Vargiolu, Nonzero-sum stochastic differential games with impulse controls: a verification theorem with applications, Math. Oper. Res. 45(1) 2020, arXiv:1605.00039v4, Section 3.2, proof of Theorem 3.3, Step 2 (p. 12), stated for either player

import Mathlib
import Definitions.hex_97.hex_7f.Def_ImpulseGames_Verification_Game
import Definitions.hex_03.hex_d8.Def_ImpulseGames_Verification_QVI

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace ImpulseGames.Verification

/-- Step 2 of the proof of Theorem 3.3 for either player `i`: on every admissible realization
of `(φ_1^*, φ_2^*)`, `V_i(x) = J^i(x; φ_1^*, φ_2^*)`. -/
theorem step_generic_eq {d k : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) (𝔽 : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → (Fin k → ℝ))
    (hW : IsBrownianBasis P 𝔽 W) (G : Game d k) (hG : G.Standing)
    (V : Player → State d → ℝ) (δ : (i : Player) → State d → G.Imp i)
    (hV : VerificationHypotheses G V δ) (x : State d) (hx : x ∈ G.S) (i : Player)
    (Y : ℕ → ℝ≥0 → Ω → State d) (hY : IsAdmissible P 𝔽 W G x (starProfile G V δ) Y) :
    V i x = payoff P G x (starProfile G V δ) Y i := by sorry

end ImpulseGames.Verification
