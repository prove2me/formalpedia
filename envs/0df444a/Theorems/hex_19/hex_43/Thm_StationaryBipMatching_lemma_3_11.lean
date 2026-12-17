-- Prove2me | Theorems.hex_19.hex_43.Thm_StationaryBipMatching_lemma_3_11
-- name    : StationaryBipMatching.lemma_3_11
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:43:44.209017+00:00
-- url     : https://prove2.me/theorems/19435c90-340d-5916-8bc7-aa228c40e1a9
-- title:
--   Lemma 3.11 — an arriving j sees all neighbours empty with probability ≲ε 1/e − ζ
-- statement:
--   There is a universal constant $\zeta>0$, independent of $\varepsilon$, such that for every online type $j$ of the modified instance, $\Pr_{Q\sim\pi^{\rm weak}}[\sum_{i\in N_j}Q_i=0]\lesssim_\varepsilon 1/e-\zeta$, i.e. at most $(1+C\max(\varepsilon,\varepsilon'))(1/e-\zeta)$ for a universal constant $C$.
--
--   Differences from the source:
--   - generalization: the instance produced by Instance Transformation and the binary-queue splitting, with ε' = b⁻¹(2ε) → any WeakSetting: an instance with TOP/BOT twins, a feasible (TLPon) solution and Properties (i), (ii), (iii), (v), with ε ∈ (0, 0.1) and any ε' > 0; reason: the proofs use only these properties; the transformed instance satisfies them, so the statement specializes to the paper's
--   - reading: "for every j ∈ [m]" → for every online type j ∈ J; reason: m is never defined; the lemma is about an arriving online type j (pp. 15–16)
--   - reading: ≲ε: ≤ (1 + C·max(ε, ε'))·(…) for some absolute C independent of ε → ∃ ζ > 0 and ∃ C ≥ 0 before every instance, j and π^weak; reason: C is an absolute constant (p. 14)
--   - reading: π^weak, the stationary distribution of Q^weak → any stationary probability mass function of the binary-queue chain Q^weak; reason: the chain is irreducible on {0,1}^I, so it is unique
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Lemma 3.11, p. 15; notation ≲ε, p. 14

import Definitions.hex_46.hex_80.Def_StationaryBipMatching_Weak

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- **Lemma 3.11** (AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Lemma 3.11, p. 15). There exists a universal constant `ζ > 0`,
independent of `ε`, such that for every online type `j`, `Pr_{Q∼π^weak}[Σ_{i∈N_j} Q_i = 0] ≲_ε 1/e − ζ`.

Formalization Note: `≲_ε` (p. 14) is `≤ (1 + C·max(ε, ε'))·(…)` with `C` universal, so `ζ` and
`C` come before the modified instance (`WeakSetting`) and `j`. `π^weak` is any stationary
distribution of `Q^weak` (Definition 3.9, binary queues). The printed "`j ∈ [m]`" is read as
`j ∈ J` (`m` is not defined in the paper). -/
theorem lemma_3_11 : ∃ ζ : ℝ, 0 < ζ ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ (m k : ℕ) (S : WeakSetting m k) (j : Fin k) (π : (Fin m → ℕ) → ℝ),
      IsStationaryPMF S.weakSystem π →
      ∑' q : Fin m → ℕ, (if ∑ i ∈ S.nbrOff j, q i = 0 then π q else 0) ≤
        (1 + C * max S.ε S.ε') * (1 / Real.exp 1 - ζ) := by sorry

end StationaryBipMatching
