-- Prove2me | Theorems.hex_38.hex_d5.Thm_ImpulseGames_Verification_step_generic_le
-- name    : ImpulseGames.Verification.step_generic_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:01:48.222074+00:00
-- url     : https://prove2.me/theorems/38d56dd1-a24a-5d97-b05f-e9420f4953e5
-- title:
--   Theorem 3.3, Step 1 for either player: $J^i(x;\varphi) \le V_i(x)$ when the opponent plays $\varphi_j^*$
-- statement:
--   Let all the standing assumptions of Section 2 hold, and let $V_1,V_2$ and $\delta_1,\delta_2$ satisfy the hypotheses of Theorem 3.3: (3.1) with continuous $\delta_i$, the QVI system (3.3a)-(3.3d), the regularity conditions (ii) and (iii). Let $x\in S$, let $i\in\{1,2\}$ be a player and $j\neq i$ the opponent, and let $\mathcal D_j=\{\mathcal M_jV_j-V_j<0\}$.
--
--   Suppose the opponent plays the candidate equilibrium strategy $\varphi_j^*=(\mathcal D_j,\delta_j)$ and player $i$ plays an arbitrary strategy $\varphi_i=(\mathcal C_i,\xi_i)$, and let the resulting pair be $x$-admissible, witnessed by a realization $Y$ of Definition 2.2. Then the payoff of player $i$ computed on $Y$ satisfies
--
--   $$J^i(x;\varphi_i,\varphi_j^*)\le V_i(x).$$
--
--   For $i=1$ this is Step 1 of the proof of Theorem 3.3; for $i=2$ it is its symmetric counterpart. The statement is uniform in the player, which is possible because the argument (Itô's formula along the diffusion pieces and the jump estimates (3.13)-(3.14)) does not use who has priority on ties.
--
--   **Formalization Note** The profile is any `π` whose `i.other` component is `(contRegion G V δ i.other, δ i.other)`; player `i`'s component is unrestricted beyond what admissibility requires.
-- source:
--   Aïd, Basei, Callegaro, Campi, Vargiolu, Nonzero-sum stochastic differential games with impulse controls: a verification theorem with applications, Math. Oper. Res. 45(1) 2020, arXiv:1605.00039v4, Section 3.2, proof of Theorem 3.3, Step 1 (pp. 10-11, eqs. (3.9)-(3.15)), stated for either player

import Mathlib
import Definitions.hex_97.hex_7f.Def_ImpulseGames_Verification_Game
import Definitions.hex_03.hex_d8.Def_ImpulseGames_Verification_QVI

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace ImpulseGames.Verification

/-- Step 1 of the proof of Theorem 3.3 for either player `i`: if the opponent `j = i.other`
plays `φ_j^* = (𝒟_j, δ_j)` and player `i` plays any strategy, then on every admissible
realization `J^i ≤ V_i(x)`. -/
theorem step_generic_le {d k : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) (𝔽 : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → (Fin k → ℝ))
    (hW : IsBrownianBasis P 𝔽 W) (G : Game d k) (hG : G.Standing)
    (V : Player → State d → ℝ) (δ : (i : Player) → State d → G.Imp i)
    (hV : VerificationHypotheses G V δ) (x : State d) (hx : x ∈ G.S) (i : Player)
    (π : Profile G) (hC : π.C i.other = contRegion G V δ i.other)
    (hξ : π.ξ i.other = δ i.other)
    (Y : ℕ → ℝ≥0 → Ω → State d) (hY : IsAdmissible P 𝔽 W G x π Y) :
    payoff P G x π Y i ≤ V i x := by sorry

end ImpulseGames.Verification
