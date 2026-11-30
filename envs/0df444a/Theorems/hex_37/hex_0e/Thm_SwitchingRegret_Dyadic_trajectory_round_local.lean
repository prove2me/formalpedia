-- Prove2me | Theorems.hex_37.hex_0e.Thm_SwitchingRegret_Dyadic_trajectory_round_local
-- name    : SwitchingRegret.Dyadic.trajectory_round_local
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:05:47.333082+00:00
-- url     : https://prove2.me/theorems/370eae18-ee67-4f96-83f6-1af10b24eb84
-- title:
--   The state of Algorithm 1 at round $t$ does not depend on the round-$t$ seeds
-- statement:
--   Run Algorithm 1 (either with restarts or as a fixed-rate continuation) from the same starting data with two families of seeds that agree on every coordinate except possibly the three round-$t$ coordinates (routing, main-branch sampling, challenge-branch sampling) of each epoch seed, where $1\le t\le T$. Then
--
--   1. the state at round $t$, after the interval launches of round $t$ (in particular $q_t$, the active set, the interval iterates, the rates and the credit), is the same for both runs;
--   2. if moreover the routing coordinates of round $t$ agree, the routing bit $b_t$ and the sampling distribution $p_t$ are the same for both runs.
--
--   This formalizes that $q_t$ and the interval states are $\mathcal H_t$-measurable and $p_t$ is $\mathcal G_t$-measurable, so that the round-$t$ seeds are fresh when $b_t$ and $i_t$ are drawn.
-- source:
--   Mengxiao Zhang, Toward Optimal Switching Regret for Multi-Armed Bandits with Oblivious Adversary, STOC 2027 submission #99, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/99.pdf, Appendix A.1 (histories $\mathcal H_t$, $\mathcal G_t$, PDF pp.16-17)

import Definitions.hex_16.hex_56.Def_SwitchingRegret_Dyadic_Continuation

open MeasureTheory

namespace SwitchingRegret.Dyadic

theorem trajectory_round_local {K T : ℕ} [NeZero K] (ell : LossTable K)
    (seeds seeds' : ℕ → EpochSeed T) (restart : Bool) (tau j t : ℕ) (ht : t ∈ Finset.Icc 1 T)
    (hagree : ∀ e (k : SeedKey T), k ≠ .inl (timeKey T t) → k ≠ .inr (.inl (timeKey T t)) →
      k ≠ .inr (.inr (.inl (timeKey T t))) → seeds e k = seeds' e k) :
    (trajectory ell seeds restart tau j t).state = (trajectory ell seeds' restart tau j t).state ∧
      ((∀ e, seeds e (.inl (timeKey T t)) = seeds' e (.inl (timeKey T t))) →
        (trajectory ell seeds restart tau j t).main = (trajectory ell seeds' restart tau j t).main ∧
        (trajectory ell seeds restart tau j t).p = (trajectory ell seeds' restart tau j t).p) := by sorry

end SwitchingRegret.Dyadic
