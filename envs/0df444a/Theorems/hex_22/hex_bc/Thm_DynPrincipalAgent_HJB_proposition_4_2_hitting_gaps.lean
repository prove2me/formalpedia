-- Prove2me | Theorems.hex_22.hex_bc.Thm_DynPrincipalAgent_HJB_proposition_4_2_hitting_gaps
-- name    : DynPrincipalAgent.HJB.proposition_4_2_hitting_gaps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T15:51:59.891311+00:00
-- url     : https://prove2.me/theorems/22bc70f5-267d-5f4b-b540-a4adf9ed91ca
-- title:
--   Gaps at the hitting times in Step 3 of Proposition 4.2 (ii)
-- statement:
--   Let Assumptions 2.2 and 3.1 hold, fix a type $\theta$ and $\delta\ge0$, and set
--   $$
--   \delta'=\Lambda_1\delta+2T\rho(\delta)\qquad\text{(4.19)}.
--   $$
--   Fix a contract path $(\eta,Z)$ with $\eta\le C_0$ and martingale part $J$, started from $x$ at time $t$. Let
--   $$
--   X_s=x-\int_t^s\big[f(\theta;r,\eta_r)+H(\theta;r,Z_r)\big]dr+J_s-J_t
--   $$
--   be the agent's continuation utility. Let
--   $$
--   \hat X_s=x-\int_t^s\big[f(\theta;r+\delta,\eta_r)+H(\theta;r+\delta,Z_r)\big]dr+J_s-J_t
--   $$
--   be its time-shifted version (4.23). Let $s\ge t$ with $s+\delta\le T$, both drifts integrable on $[t,s]$. Then:
--
--   1. (upper hitting time) if $\hat X_s=\overline L^\theta_{s+\delta}-\delta'$, then $\overline L^\theta_s-X_s\le 2\delta'$;
--   2. (lower hitting time) if $X_s=\underline L^\theta_s$, then
--   $$
--   \hat X_s-\underline L^\theta_s\le 2T\rho(\delta)\qquad\text{and}\qquad\hat X_s+\delta'-\underline L^\theta_{s+\delta}\le 2\delta'.
--   $$
--
--   These are the two pathwise estimates in Step 3 of the proof of Proposition 4.2 (ii). The first gives $\overline L^\theta_{\bar\tau}-X^x_{\bar\tau}\le 2\delta'$, which feeds the bound $I_1\le C\sqrt{\delta'}$ as in (4.17). The second gives $X^\delta_{\tau'}-\underline L^\theta_{\tau'}\le C\rho(\delta)$ for the shifted contract at the lower quitting time, which feeds the estimate of $I_3$ through Lemma 4.7. Both follow from the comparison (4.27) $|\hat X-X|\le 2T\rho(\delta)$, the monotonicity of $\overline L^\theta$ and the $\Lambda_1$-Lipschitz continuity of $\underline L^\theta$ in Assumption 3.1 (iii).
--
--   **Formalization Note** $X$ is `M.fwd θ t x η Z J s ω`; the statement is pathwise for a fixed $\omega$. The paper's constant $C\rho(\delta)$ in the second item is made explicit as $2\delta'=2\Lambda_1\delta+4T\rho(\delta)$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 4.2 (ii), Step 3, p. 26: "L̄_τ̄ − X^x_τ̄ ≤ L̄_τ̄ − X̂^x_τ̄ + δ' = L̄_τ̄ − L̄_{τ̄+δ} + 2δ' ≤ 2δ'" and "when τ = τ̲ ≤ T3δ, by (4.25) and (4.27) we have X̂^x_τ − L̲_τ = X̂^x_τ − X^x_τ ≤ Cρ(δ) ... X^δ_τ' − L̲_τ' ≤ X'_τ' + δ' − L̲_{τ'−δ} + Λ1δ ≤ Cρ(δ)".

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
theorem proposition_4_2_hitting_gaps {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) (h31 : M.A31) {Ω : Type} (t : ℝ≥0) (x δ : ℝ) (hδ : 0 ≤ δ)
    (η Z J : ℝ≥0 → Ω → ℝ) (ω : Ω) (s : ℝ≥0) (hts : t ≤ s) (hsδ : (s : ℝ) + δ ≤ M.T)
    (hη : ∀ r : ℝ≥0, t ≤ r → r ≤ s → η r ω ≤ M.C₀)
    (hint : IntegrableOn (M.drift θ η Z ω) (Icc (t : ℝ) s))
    (hint' : IntegrableOn (fun r : ℝ => M.f θ (r + δ) (η r.toNNReal ω) +
      M.H θ (r + δ) (Z r.toNNReal ω)) (Icc (t : ℝ) s)) :
    ((x - (∫ r in Icc (t : ℝ) s, (M.f θ (r + δ) (η r.toNNReal ω) +
        M.H θ (r + δ) (Z r.toNNReal ω))) + (J s ω - J t ω)) =
        M.Lbar θ (s + δ) - (M.Λ₁ * δ + 2 * M.T * M.ρ δ) →
      M.Lbar θ s - M.fwd θ t x η Z J s ω ≤ 2 * (M.Λ₁ * δ + 2 * M.T * M.ρ δ)) ∧
    (M.fwd θ t x η Z J s ω = M.Lund θ s →
      (x - (∫ r in Icc (t : ℝ) s, (M.f θ (r + δ) (η r.toNNReal ω) +
        M.H θ (r + δ) (Z r.toNNReal ω))) + (J s ω - J t ω)) - M.Lund θ s ≤ 2 * M.T * M.ρ δ ∧
      (x - (∫ r in Icc (t : ℝ) s, (M.f θ (r + δ) (η r.toNNReal ω) +
        M.H θ (r + δ) (Z r.toNNReal ω))) + (J s ω - J t ω)) + (M.Λ₁ * δ + 2 * M.T * M.ρ δ) -
        M.Lund θ (s + δ) ≤ 2 * (M.Λ₁ * δ + 2 * M.T * M.ρ δ)) := by sorry
end DynPrincipalAgent.HJB
