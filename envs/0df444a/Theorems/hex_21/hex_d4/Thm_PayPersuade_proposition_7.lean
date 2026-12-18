-- Prove2me | Theorems.hex_21.hex_d4.Thm_PayPersuade_proposition_7
-- name    : PayPersuade.proposition_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:55:47.956133+00:00
-- url     : https://prove2.me/theorems/21d4af4f-a994-5a40-ab41-bc7fb5cc7bd9
-- title:
--   Proposition 7 (Two Rides) — the optimum when incentives are not balanced, with the strict cutoff between cases (3a) and (3b)
-- statement:
--   Let n = 2 and suppose incentives are not balanced. There is an optimal contract at which transfers are a last resort, together with a stopping time T, satisfying the following. (1) For τ ≥ T, both rides have ρ^FI_i and a_i = θ_i. (2) For τ < T, ride 1 has ρ^BP_1, and a_1 = 1 iff μ^1 = 1/2. (3) If k − c_2 < δ(c_2 − c_1)μ₀^1 / (1 − δ(1 + μ₀^1 − μ₀^2)), then case (b) holds: T = 1; in period 0 ride 2 has ρ^∅_2 with a_2 = 1, and Sender pays 1 − 2μ₀^2 − γ; Sender pays nothing afterwards. Otherwise, including equality, case (a) holds: for τ < T ride 2 has ρ^γ_2, and a_2 = 1 iff μ^2 = (1−γ)/2; T − 1 is the first period in which ride 2 is accepted; and Sender never pays.
--
--   Differences from the source:
--   - encoding: ride i, its experiment ρ_i(h), "θ_i = a_i" → rides indexed by Fin n (ride i+1 is index i); ρ_i(h) is the law of the posterior probability μ^i that ride i is good under ρ(h); states and actions in Fin n → Fin 2; reason: notation only
--   - encoding: "with a_i = θ_i" for revealed rides → a_i equals the posterior probability μ^i ∈ {0, 1}; reason: when ride i is revealed, θ_i = μ^i almost surely given the recommendation
--   - encoding: Sender commits to a signal structure S : Θ → Δ(S) and Receiver best-responds; histories record signals and actions (pp. 7–9) → a contract is a Borel kernel giving, at every history, a joint law of (posterior, recommended action) whose posterior marginal is Bayes-plausible at the current prior, plus a Borel transfer rule into [0, C]; histories record posterior, recommendation, action, public signal and the public draw; reason: the paper itself adopts this belief-plus-recommendation representation (p. 7 and footnote 17); public draws are part of histories (footnote 9)
--   - encoding: for every τ and Pσ-almost all hτ, for on-path recommendations (μ, a) and almost all on-path successors hς → for every pair τ < ς, almost surely along the trajectory law; reason: the nested almost-sure statements are equivalent by disintegration of the trajectory law; the quantifier over the countably many ς commutes with almost-surely
-- source:
--   Daniel Luo, Paying and Persuading, arXiv:2503.06007v6, Proposition 7, p. 57

import Definitions.hex_d4.hex_c6.Def_PayPersuade_Loyalty

open MeasureTheory ProbabilityTheory

namespace PayPersuade

/-- Proposition 7 (Two Rides; arXiv:2503.06007v6, p. 57). Let `n = 2` and suppose incentives are not
balanced. There is an optimal contract at which transfers are a last resort and, for some stopping
time `T`: (1) for `τ ≥ T` both rides are revealed and followed (`aᵢ = θᵢ`); (2) for `τ < T` ride 1
has `ρ₁^BP` with `a₁ = 1` iff `μ¹ = 1/2`; (3) if `k - c₂ < δ(c₂ - c₁)μ₀¹ / (1 - δ(1 + μ₀¹ - μ₀²))`
then (b) `T = 1`, in period 0 ride 2 has `ρ₂^∅` with `a₂ = 1` and Sender pays `1 - 2μ₀² - γ`, and
pays nothing afterwards; otherwise (a) for `τ < T` ride 2 has `ρ₂^γ` with `a₂ = 1` iff
`μ² = (1 - γ)/2`, `T - 1` is the first period in which ride 2 is accepted, and Sender never pays. -/
theorem proposition_7 (E : Env (Rides 2) (Rides 2) Unit) (μ₀ : Belief (Rides 2))
    (cost q : Fin 2 → ℝ) (hR : IsRideshare E μ₀ cost q) (m : Fin 2)
    (hm : IsMarginalRide cost q E.δ m) (hnb : ¬ Balanced cost q E.δ E.k m) :
    ∃ σ : Contract E μ₀, ∃ T : Path (Rides 2) (Rides 2) Unit → WithTop ℕ,
      Optimal σ ∧ TransfersLastResort σ ∧
      IsStoppingTime (historyFiltration (Rides 2) (Rides 2) Unit) T ∧
      (∀ τ : ℕ, ∀ᵐ x ∂pathLaw σ (E.noInfoPenal μ₀) RStrategy.obey, T x ≤ τ → ∀ i,
        rideExpAt σ x τ i = expFI q i ∧ rideAct (x.rec τ).recAct i = ridePost (x.rec τ).post i) ∧
      (∀ τ : ℕ, ∀ᵐ x ∂pathLaw σ (E.noInfoPenal μ₀) RStrategy.obey, (τ : WithTop ℕ) < T x →
        rideExpAt σ x τ 0 = expBP q 0 ∧
          (rideAct (x.rec τ).recAct 0 = 1 ↔ ridePost (x.rec τ).post 0 = 1 / 2)) ∧
      (E.k - cost 1 < E.δ * (cost 1 - cost 0) * q 0 / (1 - E.δ * (1 + q 0 - q 1)) →
        (∀ᵐ x ∂pathLaw σ (E.noInfoPenal μ₀) RStrategy.obey, T x = 1) ∧
        (∀ᵐ x ∂pathLaw σ (E.noInfoPenal μ₀) RStrategy.obey,
          rideExpAt σ x 0 1 = expNone q 1 ∧ rideAct (x.rec 0).recAct 1 = 1 ∧
            transferFlow σ 0 x = 1 - 2 * q 1 - twoRideGamma q E.δ) ∧
        (∀ τ : ℕ, 1 ≤ τ → ∀ᵐ x ∂pathLaw σ (E.noInfoPenal μ₀) RStrategy.obey,
          transferFlow σ τ x = 0)) ∧
      (¬ (E.k - cost 1 < E.δ * (cost 1 - cost 0) * q 0 / (1 - E.δ * (1 + q 0 - q 1))) →
        (∀ τ : ℕ, ∀ᵐ x ∂pathLaw σ (E.noInfoPenal μ₀) RStrategy.obey, (τ : WithTop ℕ) < T x →
          rideExpAt σ x τ 1 = expGamma q E.δ ∧
            (rideAct (x.rec τ).recAct 1 = 1 ↔
              ridePost (x.rec τ).post 1 = (1 - twoRideGamma q E.δ) / 2)) ∧
        (∀ᵐ x ∂pathLaw σ (E.noInfoPenal μ₀) RStrategy.obey, T x = firstAcceptRide2 x + 1) ∧
        (∀ τ : ℕ, ∀ᵐ x ∂pathLaw σ (E.noInfoPenal μ₀) RStrategy.obey, transferFlow σ τ x = 0)) := by sorry

end PayPersuade
