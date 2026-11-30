-- Prove2me | Theorems.hex_39.hex_37.Thm_SwitchingRegret_Dyadic_run_epoch_agree
-- name    : SwitchingRegret.Dyadic.run_epoch_agree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:05:08.272879+00:00
-- url     : https://prove2.me/theorems/3937b333-e735-5460-904e-d4d157c1730c
-- title:
--   A reached epoch coincides with its fixed-rate continuation
-- statement:
--   Let $2\le K<T$, $\ell\in[0,1]^{T\times K}$, let $\omega=(\omega_1,\ldots)$ be a run seed and $j\in\{1,\ldots,T\}$. Let $\tau_j$ be the first round of epoch $j$ in the run of Algorithm 1 ($\tau_j=T+1$ if epoch $j$ is not reached).
--
--   1. $\tau_j$ does not depend on the epoch-$j$ seed $\omega_j$: replacing $\omega_j$ by any other epoch seed leaves $\tau_j$ unchanged.
--   2. If epoch $j$ is reached ($\tau_j\le T$), then the rounds of epoch $j$ are exactly $\{\tau_j,\ldots,\rho_j\}$, where $\rho_j$ is the stopping round of the fixed-rate continuation of epoch $j$ from $\tau_j$ driven by $\omega_j$, and at every such round the decision of the algorithm (state, routing bit, sampling distribution and arm) equals that of the continuation.
--
--   This is the coupling of each reached epoch with its fixed-rate continuation, stated as proof content rather than assumed.
-- source:
--   Mengxiao Zhang, Toward Optimal Switching Regret for Multi-Armed Bandits with Oblivious Adversary, STOC 2027 submission #99, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/99.pdf, Section 4 (PDF p.10: the continuation and the actual algorithm coincide on $I_j$) and Appendix A.1 (PDF p.18)

import Definitions.hex_16.hex_56.Def_SwitchingRegret_Dyadic_Continuation

open MeasureTheory

namespace SwitchingRegret.Dyadic

theorem run_epoch_agree {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell) (omega : RunSeed T)
    (j : ℕ) (hj : j ∈ Finset.Icc 1 T) :
    (∀ xi : EpochSeed T, epochStart (run ell (Function.update omega (timeKey T j) xi)) j =
        epochStart (run ell omega) j) ∧
      (epochStart (run ell omega) j ≤ T →
        epochRounds (run ell omega) j = Finset.Icc (epochStart (run ell omega) j)
          (rho ell j (epochStart (run ell omega) j) (omega (timeKey T j))) ∧
        ∀ t ∈ epochRounds (run ell omega) j,
          run ell omega t = cont ell j (epochStart (run ell omega) j) (omega (timeKey T j)) t) := by sorry

end SwitchingRegret.Dyadic
