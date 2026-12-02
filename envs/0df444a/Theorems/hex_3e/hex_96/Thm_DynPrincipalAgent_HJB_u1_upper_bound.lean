-- Prove2me | Theorems.hex_3e.hex_96.Thm_DynPrincipalAgent_HJB_u1_upper_bound
-- name    : DynPrincipalAgent.HJB.u1_upper_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:50:42.55032+00:00
-- url     : https://prove2.me/theorems/3e964b1f-5b3c-5223-979b-61b2e50b5680
-- title:
--   Prop. 4.4: $u_1(\theta;t,x)\le C\sqrt{T-t}\,(1+(\overline L^\theta_t-x+T-t-x)^{1/2})$
-- statement:
--   Let Assumptions 2.2 and 3.1 hold, and let $u_1(\theta;t,x)$ be the principal's value with at most one quitting (3.9),
--   $$u_1(\theta;t,x)=\sup_{(\eta,Z)\in\mathcal A^\theta_{t,x}}\mathbb E^{\theta,Z}\Big[\int_t^{\tau}\big[I^h(\theta;s,Z_s)-\eta_s\big]ds+u_0(\tau)\mathbf 1_{\{\tau<T\}}\Big],\qquad\tau=\tau^{\theta;t,x,\eta,Z}.$$
--   There is a constant $C>0$, depending only on $T$, $C_0$ and $\Lambda_0$, such that for every type $\theta$, every $t\in[0,T)$ and every $x\le\overline L^\theta_t$,
--   $$u_1(\theta;t,x)\le C\sqrt{T-t}\,\Big(1+\big(\overline L^\theta_t-x+T-t-x\big)^{1/2}\Big).$$
--
--   In particular $\limsup_{t\uparrow T}u_1(\theta;t,x)\le0$ for each fixed $x<0$. This is the upper half of the boundary condition $u_1(\theta;T-,x)=0$ in (4.4) of Proposition 4.4. It follows the paper's argument: the running reward is controlled by the energy estimate of Lemma 2.5, and the value of a new hire is at most $C\sqrt{T-t}$ by Lemma 3.6, since $c^P\ge0$.
--
--   **Formalization Note** $u_1$ is `u1`, the supremum of the recorded values (with $\sup\emptyset=0$). The bound is proved for each recorded value, so it holds for the supremum in every case.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Proposition 4.4 (second boundary condition in (4.4)), p. 18, and its proof on p. 25 ("J1(θ;t,x,η,Z) ≤ E^{θ,Z}[∫_t^T (C|Z_s| + |η_s|) ds + 1{τ<T}(u0(T) + sup_{t≤s≤T}|u0(s) − u0(T)|)] ≤ C√(T−t) + ρ0(T−t)").

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem u1_upper_bound (T : ℝ≥0) (C₀ Λ₀ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    M.A31 → ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t x : ℝ), 0 ≤ t → t < M.T →
      x ≤ M.Lbar θ t →
      M.u1 S θ t x ≤ C * Real.sqrt ((M.T : ℝ) - t) *
        (1 + Real.sqrt (M.Lbar θ t - x + ((M.T : ℝ) - t - x))) := by sorry
end DynPrincipalAgent.HJB
