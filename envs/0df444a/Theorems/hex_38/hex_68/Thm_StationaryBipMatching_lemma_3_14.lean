-- Prove2me | Theorems.hex_38.hex_68.Thm_StationaryBipMatching_lemma_3_14
-- name    : StationaryBipMatching.lemma_3_14
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:44:02.772156+00:00
-- url     : https://prove2.me/theorems/3868aad3-926f-5f99-bf0a-dc4f25689c78
-- title:
--   Lemma 3.14 — constant-probability gap between Σγθ and t_iΓ_i
-- statement:
--   There are universal constants $c,\delta\in(0,1)$, independent of $\varepsilon$, such that on every modified instance with $\varepsilon,\varepsilon'\in(0,0.1)$, for every online type $j$ and every $i\in N^\downarrow_j$, in steady state $\Pr\big[\sum_{k\in N_i}\gamma_k\theta_{i,k}\le(1-c)\,t_i\Gamma_i\,\big|\,t_i,TE_j,\bigwedge_{i'\in N^\downarrow_j}A_{i'}\big]\ge c\cdot1[t_i\ge\tau^*_i]$ with $\tau^*_i=(\delta\Gamma_i)^{-1}$; the conditional statement is read for every Borel set $B$ of values of $t_i$ and holds up to any $\eta>0$ for all large $t$.
--
--   Differences from the source:
--   - generalization: the instance produced by Instance Transformation and the binary-queue splitting, with ε' = b⁻¹(2ε) → any WeakSetting: an instance with TOP/BOT twins, a feasible (TLPon) solution and Properties (i), (ii), (iii), (v), with ε ∈ (0, 0.1) and any ε' > 0; reason: the proofs use only these properties; the transformed instance satisfies them, so the statement specializes to the paper's
--   - reading: binary queues (Appendix D.3.1: "if there is some offline vertex in the queue that is not matched yet, the queue cannot grow bigger") → queues hold at most one waiting node; for A_i and t_i a new type-i arrival replaces the waiting node, so the queue is non-empty exactly when the latest arrival is present and not depleted; reason: the proof of Lemma 3.13 (pp. 37–38) uses exactly this: Q_i = 0 iff A_i = 0 or a depletion since the latest arrival; the queue-length law is the same either way
--   - reading: quantities at t_∞, "some time when Q^weak is in steady-state" → the process started empty at time 0, with t → ∞; reason: the stationary law is the limit law of the ergodic chain (Claim A.4)
--   - encoding: Pr[gap | t_i, TE_j, ⋀A] ≥ c·1[t_i ≥ τ*_i] (conditioning on the continuous t_i) → for every Borel B: P(gap ∧ t_i ∈ B ∧ G) ≥ c·P(t_i ∈ B ∩ [τ*_i, ∞) ∧ G), G = TE_j ∧ ⋀A; reason: an almost-sure inequality between conditional probabilities given t_i and G is equivalent to its integrated form over every Borel set
--   - reading: c, δ universal, "independent of ε", with ε ∈ (0, 0.1) and ε' = b⁻¹(2ε) → ∃ c, δ ∈ (0,1), uniformly over instances with ε' < 0.1 (ε < 0.1 is a WeakSetting field); reason: b is the boost function of Observations 3.1–3.3, which are stated for arguments in (0, 0.1), so ε' = b⁻¹(2ε) lies in (0, 0.1); the proof uses exactly this range (u(ε', κ) ≥ 0.1 for 0 < ε', κ < 0.1, Lemma 3.20, pp. 22–23; D.7.1, pp. 40–41)
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Lemma 3.14, p. 18; Lemma 3.20, pp. 22–23

import Definitions.hex_46.hex_80.Def_StationaryBipMatching_Weak

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- **Lemma 3.14** (AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Lemma 3.14, p. 18). There exist universal constants
`c, δ ∈ (0,1)`, independent of `ε`, such that for each `i ∈ N↓_j`,
`Pr[Σ_{k∈N_i} γ_k θ_{i,k} ≤ (1 − c)·t_i·Γ_i | t_i, TE_j, ⋀_{i'∈N↓_j} A_{i'}] ≥ c·1[t_i ≥ τ*_i]`,
where `τ*_i = (δ·Γ_i)⁻¹`.

Formalization Note: the conditional probability given the continuous variable `t_i` and the
event `G = TE_j ∧ ⋀ A_{i'}` is encoded through every Borel set `B`:
`P(gap ∧ t_i ∈ B ∧ G) ≥ c·P(t_i ∈ B ∩ [τ*_i, ∞) ∧ G)`, in steady state, i.e. up to any `η > 0`
for all large `t`. The constants are uniform over the modified instances of Section 3 with
`ε, ε' ∈ (0, 0.1)`: `ε < 0.1` is a field of `WeakSetting`, and `ε' < 0.1` is the range of
`ε' = b⁻¹(2ε)` for the boost function `b` of Observations 3.1–3.3 (defined for arguments in
`(0, 0.1)`), which is also the regime the proof uses (`u(ε', κ) ≥ 0.1 for 0 < ε', κ < 0.1`,
Lemma 3.20, pp. 22–23; Appendix D.7.1, pp. 40–41). -/
theorem lemma_3_14 : ∃ c δ : ℝ, 0 < c ∧ c < 1 ∧ 0 < δ ∧ δ < 1 ∧
    ∀ (m k : ℕ) (S : WeakSetting m k), S.ε' < 1 / 10 → ∀ (j : Fin k), ∀ i ∈ S.botNbr j,
      ∀ B : Set ℝ, MeasurableSet B → ∀ η : ℝ, 0 < η → ∃ T : ℝ, ∀ t ≥ T,
        c * (seedLaw {ω | S.sinceArrival t ω i ∈ B ∩ Set.Ici (δ * S.bigGamma i)⁻¹ ∧
            S.te (S.qWeak t ω) j = 1 ∧ ∀ i' ∈ S.botNbr j, S.presentAt t ω i'}).toReal ≤
          (seedLaw {ω | ∑ kk ∈ S.nbrOn i, S.M.onRate kk * S.theta t ω i kk ≤
              (1 - c) * S.sinceArrival t ω i * S.bigGamma i ∧ S.sinceArrival t ω i ∈ B ∧
            S.te (S.qWeak t ω) j = 1 ∧ ∀ i' ∈ S.botNbr j, S.presentAt t ω i'}).toReal + η := by sorry

end StationaryBipMatching
