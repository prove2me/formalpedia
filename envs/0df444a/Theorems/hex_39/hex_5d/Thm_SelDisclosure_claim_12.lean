-- Prove2me | Theorems.hex_39.hex_5d.Thm_SelDisclosure_claim_12
-- name    : SelDisclosure.claim_12
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:34.154315+00:00
-- url     : https://prove2.me/theorems/395dc5ff-db5a-548a-b04e-3f4cf190a6a4
-- title:
--   Claim 12 — any further merge of the minimal experiment is strictly costly for some prior (corrected: distinct states)
-- statement:
--   **Claim 12 (Minimality).** Fix the receiver's utility $u_r$, the states $\Theta$ (strictly ordered) and the data-mass density $g$. Let $\mathcal E$ be obtained from $\mathcal E^*$ by merging all outcomes outside $S^*$, suppose $\arg\max_d f^*_k(d)/f^*_j(d)$ is unique for all $j<k$, and let $\mathcal E'$ merge some (at least two distinct) outcomes of $\mathcal E$. Then there is a prior $\beta_0$ such that the receiver is strictly better off with $\mathcal E$ than with $\mathcal E'$: its ex-ante expected utility in the imitation equilibrium is strictly higher.
--
--   Differences from the source:
--   - correction: Θ with θ_1 ≤ … ≤ θ_J (ties allowed by the model) → θ_1 < … < θ_J (StrictMono); reason: with tied states the claim fails: if θ_1 = θ_2 (J = 2) the receiver's payoff u_r(θ_1, θ_1) does not depend on the experiment, so no prior makes E strictly better; see DISPROOF.md; excluded cases: tied states
--   - reading: E is obtained from E* by merging S* → E merges all outcomes of 𝒟* \ S* into one (`mergeOutside`); reason: the operation of Proposition 11, which the sentence after it calls the minimal experiment
--   - reading: E' merges some outcomes in E → a merge map π from E's outcomes that is not injective (identifies at least two distinct outcomes); reason: merging no outcomes would leave E unchanged
--   - encoding: the receiver's payoff E_{a,θ}[u_r(a)] with u_r single-peaked at the posterior mean → `eqReceiverPayoff`: ∫ u_r(E_{β(·|m)}[θ], θ) d(q ⊗ σ), with `IsReceiverUtility G ur` (differentiable, strictly single-peaked expected utility); reason: the receiver best-responds with the posterior mean; u_r is a parameter satisfying the standing assumption (pp. 4–5), not only squared loss
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Claim 12, p. 22 (PDF 23)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_0b.hex_fe.Def_SelDisclosure_IsReceiverUtility
import Definitions.hex_43.hex_3e.Def_SelDisclosure_eqReceiverPayoff
import Definitions.hex_42.hex_49.Def_SelDisclosure_Splinters

open MeasureTheory ProbabilityTheory Filter Topology

namespace SelDisclosure

open Classical in
/-- **Claim 12** (Minimality; Gao, arXiv:2204.07191v3, Claim 12, p. 22 (PDF 23); corrected).
Fix the receiver's utility `u_r`, the states `Θ` and the data-mass density `g`. Let `E` be the
experiment obtained from `E* = (𝒟*, {f*_j})` by merging all outcomes outside
`S* = ⋃_{j<k} argmax_d f*_k(d)/f*_j(d)` into one outcome, suppose every
`argmax_d f*_k(d)/f*_j(d)` (`j < k`) is a single outcome, and let `E'` merge some outcomes of `E`
(a merge `π` that identifies at least two distinct outcomes of `E`). Then there is a prior `β₀`
under which the receiver is strictly better off with `E` than with `E'`: in the main-text games
with states `Θ`, density `g` and prior `β₀`, the receiver's ex-ante expected utility in the
imitation equilibrium is strictly higher with `E` than with `E'`.

Correction: the states are assumed strictly increasing, `θ_1 < … < θ_J`; with tied states the
receiver's payoff need not depend on the experiment (e.g. `θ_1 = θ_2 = θ_3`). -/
theorem claim_12 {J : ℕ} {D D'' : Type*} [Fintype D] [Fintype D''] [DecidableEq D'']
    (Gstar : Game J D) (hGstar : MainTextData Gstar) (hθ : StrictMono Gstar.θ)
    (ur : ℝ → ℝ → ℝ) (hur : IsReceiverUtility Gstar ur)
    (huniq : ∀ j k : Fin J, j < k → ∀ d d' : D,
      (∀ d₀, ENNReal.ofReal (Gstar.f k d₀) / ENNReal.ofReal (Gstar.f j d₀) ≤
        ENNReal.ofReal (Gstar.f k d) / ENNReal.ofReal (Gstar.f j d)) →
      (∀ d₀, ENNReal.ofReal (Gstar.f k d₀) / ENNReal.ofReal (Gstar.f j d₀) ≤
        ENNReal.ofReal (Gstar.f k d') / ENNReal.ofReal (Gstar.f j d')) → d = d')
    (π : Option (pairArgmaxSet Gstar.f) → D'') (hπ : ¬ Function.Injective π) :
    ∃ p : Fin J → ℝ, IsBeliefVec p ∧
      ∀ (G1 : Game J (Option (pairArgmaxSet Gstar.f))) (G2 : Game J D''),
        G1.θ = Gstar.θ → G2.θ = Gstar.θ → G1.g = Gstar.g → G2.g = Gstar.g →
        G1.prior = p → G2.prior = p →
        (∀ j o, G1.f j o = mergeOutside Gstar.f (pairArgmaxSet Gstar.f) j o) →
        (∀ j d, G2.f j d = ∑ o ∈ Finset.univ.filter (fun o => π o = d), G1.f j o) →
        ∀ (σ1 : Kernel (ℝ × Fin J) (Option (pairArgmaxSet Gstar.f) → ℝ))
          (β1 : (Option (pairArgmaxSet Gstar.f) → ℝ) → Fin J → ℝ)
          (σ2 : Kernel (ℝ × Fin J) (D'' → ℝ)) (β2 : (D'' → ℝ) → Fin J → ℝ),
          IsImitationEq G1 σ1 β1 → IsImitationEq G2 σ2 β2 →
            eqReceiverPayoff G2 ur σ2 β2 < eqReceiverPayoff G1 ur σ1 β1 := by sorry

end SelDisclosure
