-- Prove2me | Theorems.hex_30.hex_03.Thm_SwitchingRegret_Dyadic_cont_path_eq
-- name    : SwitchingRegret.Dyadic.cont_path_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:04:52.437263+00:00
-- url     : https://prove2.me/theorems/3003d9c5-f58f-5d7d-abfc-f2c47f6342d2
-- title:
--   The main-learner path of a continuation depends only on routing and main seeds
-- statement:
--   Consider the fixed-rate continuation of epoch $j$ started at round $\tau$ under two epoch seeds $\xi,\xi'$.
--
--   1. If for every round the routing coordinates of $\xi$ and $\xi'$ lie on the same side of $1/2$ and the main-branch sampling coordinates coincide, then at every round $t$ the main distribution $q_t$ and the routing bit $b_t$ are the same under $\xi$ and $\xi'$.
--   2. If in addition all non-routing coordinates coincide, then the two continuations make identical decisions at every round.
--
--   The first part says that the main learner's sequence $(q_t)$, hence the advantages $A_J(n)$, is determined by the routing bits and the main-branch seeds, independently of the interval rates and the challenge seeds; the second says routing seeds act only through their threshold.
-- source:
--   Mengxiao Zhang, Toward Optimal Switching Regret for Multi-Armed Bandits with Oblivious Adversary, STOC 2027 submission #99, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/99.pdf, Appendix A.1, definition of $\mathcal F^{\rm path}_j$ (PDF p.17)

import Definitions.hex_16.hex_56.Def_SwitchingRegret_Dyadic_Continuation

open MeasureTheory

namespace SwitchingRegret.Dyadic

theorem cont_path_eq {K T : ℕ} [NeZero K] (ell : LossTable K) (j tau : ℕ) (xi xi' : EpochSeed T)
    (hroute : ∀ k, (xi (.inl k) < 1 / 2 ↔ xi' (.inl k) < 1 / 2))
    (hmain : ∀ k, xi (.inr (.inl k)) = xi' (.inr (.inl k))) (t : ℕ) :
    ((cont ell j tau xi t).state.q = (cont ell j tau xi' t).state.q ∧
      (cont ell j tau xi t).main = (cont ell j tau xi' t).main) ∧
      ((∀ k, xi (.inr k) = xi' (.inr k)) → cont ell j tau xi t = cont ell j tau xi' t) := by sorry

end SwitchingRegret.Dyadic
