-- Prove2me | Theorems.hex_22.hex_da.Thm_ReputationExit_lemma_1
-- name    : ReputationExit.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:31.449472+00:00
-- url     : https://prove2.me/theorems/22da9c68-cf66-5140-ad56-b9c8b0fa5898
-- title:
--   Lemma 1 — a non-commitment history reveals rationality
-- statement:
--   Assume the standing assumptions and a prior $\mu_0(\omega_R)=p\in(0,1]$ on the types $\{\omega_R,\omega_{c^*}\}$. In every sequential equilibrium $(\sigma,\mu)$, at every history $h^t$ whose long-run record contains an action other than $c^*$, $\mu(h^t)(\omega_R)=1$.
--
--   Differences from the source:
--   - reading: a full-support prior (p. 9); mu_0(omega_R) = 1 in Section 3.1 → p in (0,1]; reason: the lemma is used both with reputation and under complete information; at p = 0 the rational type has no weight
--   - reading: consistency: (sigma^n, mu^n) -> (sigma, mu), sigma^n in the strong topology of Luo (2025), supp(P^sigma^n) = H → fully supported trembles of the rational type converging history-wise in action probabilities, with action-record Bayes posteriors converging history-wise to mu; reason: Luo (2025) is not available; on countable C pointwise convergence of masses is total-variation convergence at each history; footnote 9 reads histories as long-run action records, and signal likelihoods cancel in Bayes rule because both types face the same short-run play
--   - reading: public randomization device (p. 8) → not modeled; histories are (y_s, c_s)_{s<t} as printed; reason: Definition 1, footnote 13 and every statement use these histories; the equilibria constructed in the proofs (pp. 27-34) use continuation values attained by pure stationary profiles
--   - generalization: the section's standing Assumptions 1 and 2 and connectedness of N(beta c*) (p. 11, p. 7) → not assumed; reason: the proof on p. 29 uses only consistency; the Lean claim specializes to the printed one
-- source:
--   arXiv:2404.18884v8, Lemma 1, p. 16

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

set_option autoImplicit false

namespace ReputationExit

open Set

/-- Luo, arXiv:2404.18884v8, Lemma 1, p. 16: in every sequential equilibrium, at every history
whose long-run record is not `(c*, …, c*)`, the belief on the rational type is one. -/
theorem lemma_1 {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (cstar : G.toEnv.C)
    (p : ℝ) (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (σ : G.toEnv.Strategy) (μ : G.toEnv.History → ℝ)
    (hσ : G.toEnv.IsSequentialEquilibrium cstar 1 p σ μ) :
    ∀ h : G.toEnv.History, (∃ yc ∈ h, yc.2 ≠ cstar) → μ h = 1 := by sorry

end ReputationExit
