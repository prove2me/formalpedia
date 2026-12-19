-- Prove2me | solution 1 for ReputationExit.ic_small_variance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:33:32.588642+00:00
-- url     : https://prove2.me/submissions/675aa6b0-d212-4fc8-b57f-9c31c645917f

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Theorems.hex_06.hex_6f.Thm_ReputationExit_survival_chebyshev
import Theorems.hex_e3.hex_43.Thm_ReputationExit_static_zero_cost
import Theorems.hex_87.hex_51.Thm_ReputationExit_ic_limit_algebra

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set

/-- **The incentive constraint holds for small prior variance** (proof of Theorem 2, p. 36,
"together this implies the incentive constraint holds"): if the regime survives every state
`θ ≥ μ - η` under the profile `π` played against the commitment, `π₀` is a Nash profile against
zero cost, and `var(θ)/η² · (2 - κ) < 1 - κ`, then `P(c*) - P(0) > κ (1 - P(0))`. -/
theorem ic_small_variance_main (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    {C : Set ℝ} (h0 : (0 : ℝ) ∈ C) (π0 : AttackProfile) (hπ0 : π0 ∈ G.nash ς (PMF.pure ⟨0, h0⟩))
    (π : AttackProfile) (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ)) {η : ℝ}
    (hη : 0 < η) (hη1 : η < 1 - G.mu)
    (hπ : ∀ θ, G.mu - η ≤ θ → G.attackMass ς π.1 θ ≤ θ) {k : ℝ} (hk : k < 1)
    (hsmall : G.variance / η ^ 2 * (2 - k) < 1 - k) :
    k * (1 - G.survivalProb ς π0.1) < G.survivalProb ς π.1 - G.survivalProb ς π0.1 := by
  have hA3' := hA3
  obtain ⟨-, -, -, hppos, -, -, -, -, hpi, hp1, -⟩ := hA3'
  have hV : 0 ≤ G.variance / η ^ 2 := by
    unfold RegimeGame.variance
    exact div_nonneg (integral_nonneg (fun θ => mul_nonneg (sq_nonneg _) (hppos θ).le))
      (sq_nonneg _)
  have hf : 1 - G.variance / η ^ 2 ≤ G.survivalProb ς π.1 :=
    (survival_chebyshev G hpi (fun θ => (hppos θ).le) hp1 hvar hη ς π.1).1 hπ
  have hf0 : G.survivalProb ς π0.1 ≤ G.variance / η ^ 2 :=
    (static_zero_cost G hς hA3 h0 π0 hπ0 hvar hη hη1).2.2.2
  exact (ic_limit_algebra (f := G.survivalProb ς π.1) (f0 := G.survivalProb ς π0.1) (k := k)
    (ε := G.variance / η ^ 2)).1 hk hV hsmall hf hf0

end ReputationExit

open ReputationExit MeasureTheory Set in
theorem solution (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    {C : Set ℝ} (h0 : (0 : ℝ) ∈ C) (π0 : AttackProfile) (hπ0 : π0 ∈ G.nash ς (PMF.pure ⟨0, h0⟩))
    (π : AttackProfile) (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ)) {η : ℝ}
    (hη : 0 < η) (hη1 : η < 1 - G.mu)
    (hπ : ∀ θ, G.mu - η ≤ θ → G.attackMass ς π.1 θ ≤ θ) {k : ℝ} (hk : k < 1)
    (hsmall : G.variance / η ^ 2 * (2 - k) < 1 - k) :
    k * (1 - G.survivalProb ς π0.1) < G.survivalProb ς π.1 - G.survivalProb ς π0.1 :=
  ReputationExit.ic_small_variance_main G hς hA3 h0 π0 hπ0 π hvar hη hη1 hπ hk hsmall
