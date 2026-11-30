-- Prove2me | Theorems.hex_11.hex_f2.Thm_SwitchingRegret_Dyadic_trajectory_measurable
-- name    : SwitchingRegret.Dyadic.trajectory_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:04:56.334549+00:00
-- url     : https://prove2.me/theorems/11f2a458-4e5c-57b9-a99a-00e62b882afc
-- title:
--   Measurability of every quantity of Algorithm 1 in its seeds
-- statement:
--   Let the seeds of Algorithm 1 depend measurably on a parameter $\theta$ (each seed coordinate of each epoch is a measurable function of $\theta$). Then, for every round $t$, the decision of the algorithm at round $t$ depends measurably on $\theta$: the sampling distribution $p_t$, the main distribution $q_t$, the interval iterates $x_{t,J}$, the interval rates, the credit, the sampled arm, the routing bit and the epoch label are measurable functions of $\theta$, and for every interval $J$ the event $\{J\in A_t\}$ is measurable.
--
--   This holds for the actual algorithm (with restarts) and for every fixed-rate continuation, and it is what makes all expectations in the analysis well defined.
-- source:
--   Mengxiao Zhang, Toward Optimal Switching Regret for Multi-Armed Bandits with Oblivious Adversary, STOC 2027 submission #99, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/99.pdf, Algorithm 1 (PDF p.5) and Appendix A.1

import Definitions.hex_16.hex_56.Def_SwitchingRegret_Dyadic_Continuation

open MeasureTheory

namespace SwitchingRegret.Dyadic

theorem trajectory_measurable {K T : ℕ} [NeZero K] {Θ : Type*} [MeasurableSpace Θ]
    (ell : LossTable K) (seeds : Θ → ℕ → EpochSeed T)
    (hs : ∀ e (k : SeedKey T), Measurable fun θ => seeds θ e k)
    (restart : Bool) (tau j t : ℕ) :
    let c := fun θ => trajectory ell (seeds θ) restart tau j t
    (∀ i, Measurable fun θ => (c θ).p i) ∧ (∀ i, Measurable fun θ => (c θ).state.q i) ∧
      (∀ J i, Measurable fun θ => (c θ).state.x J i) ∧
      (∀ J, Measurable fun θ => (c θ).state.rates J) ∧
      Measurable (fun θ => (c θ).state.credit) ∧ Measurable (fun θ => (c θ).arm) ∧
      Measurable (fun θ => (c θ).main) ∧ Measurable (fun θ => (c θ).state.epoch) ∧
      (∀ J, MeasurableSet {θ | J ∈ (c θ).state.active}) := by sorry

end SwitchingRegret.Dyadic
