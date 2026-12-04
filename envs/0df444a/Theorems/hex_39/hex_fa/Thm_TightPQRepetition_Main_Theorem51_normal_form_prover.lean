-- Prove2me | Theorems.hex_39.hex_fa.Thm_TightPQRepetition_Main_Theorem51_normal_form_prover
-- name    : TightPQRepetition.Main.Theorem51.normal_form_prover
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T13:42:36.747156+00:00
-- url     : https://prove2.me/theorems/39fa5aa7-d036-519a-ac41-a2ec30b2e913
-- title:
--   A QPT prover against the repeated encrypted verifier has a polynomial-size normal form
-- statement:
--   Let $E$ and $V$ be efficient, $B$ a QPT prover and $k'$ polynomially bounded. Then there is a family $B'$ of valid provers of polynomial size, in the normal form used in the proof of Theorem 5.1 (the controller forwards the current query to the core and the core outcome to the verifier), with the same acceptance probability as $B$ against $\hat V^{k',t'}$ and the same conditional tail probabilities, for every $\lambda$ and $t'$. The family $B'$ is not claimed to be QPT in the sense of the definitions.
-- source:
--   Brakerski, Z., Huang, A., Kalai, Y. T. and Spooner, N., Tight Post-Quantum Parallel Repetition for Private-Coin Arguments, STOC 2027 submission 158, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/158.pdf, p. 22, the reduction to a prover in normal form (start of the proof of Theorem 5.1); a step of our proof of Theorem 5.1

import Definitions.hex_c8.hex_9f.Def_TightPQRepetition_Main_Reduction

namespace TightPQRepetition.Main.Theorem51

open QAlgorithms TightPQRepetition.Main

theorem normal_form_prover (E : EncScheme) (hE : E.IsEfficient) (V : Verifier) (hV : V.IsEfficient)
    (B : ℕ → Strategy) (hB : IsQPT B) (k' : ℕ → ℕ) (hk' : PolyBound k') :
    ∃ B' : ℕ → Strategy,
      (∀ lam, (B' lam).Valid) ∧ PolyBound (fun lam => (B' lam).size) ∧
      (∀ lam, (B' lam).IsNormalForm (V.rounds lam)) ∧
      ∀ lam t',
        (B' lam).acceptProb (hatPar E V (k' lam) t') lam
          = (B lam).acceptProb (hatPar E V (k' lam) t') lam ∧
        ∀ (rstar : Bits) (s : ℤ),
          tailGiven E V (B' lam) lam (k' lam) t' rstar s
            = tailGiven E V (B lam) lam (k' lam) t' rstar s := by sorry

end TightPQRepetition.Main.Theorem51
