-- Prove2me | Theorems.hex_19.hex_a5.Thm_InterferenceDecision_fmc_lln_irred
-- name    : InterferenceDecision.fmc_lln_irred
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:27:43.049391+00:00
-- url     : https://prove2.me/theorems/19a5a021-65d7-5633-b2c0-b97513a1cd67
-- title:
--   Ergodic law of large numbers for irreducible finite Markov chains
-- statement:
--   Let $T$ be an irreducible transition matrix on a finite nonempty set $S$. Then $T$ has a unique invariant distribution $\varphi$, and for every initial distribution $\mu$ and every $f:S\to\mathbb R$, if $X_0\sim\mu$ and $X_{i+1}\sim T(X_i,\cdot)$,
--
--   $$\frac1N\sum_{i<N}f(X_i)\;\to_p\;\sum_{x\in S}\varphi(x)f(x)\qquad(N\to\infty).$$
--
--   No aperiodicity is assumed. This is the ergodic theorem behind the variance-estimator limits of Theorems A.2 and A.3 for general Markov-chain experiments.
--
--   **Formalization Note** `stationaryDist T` is the unique invariant probability vector when it exists; the statement asserts existence and uniqueness for irreducible $T$, then the law of large numbers on the finite path law.
-- source:
--   Johari, Li, Murthy, Weintraub, arXiv:2410.06580v4, Appendix A.1-A.2 (pp. 43-51): irreducible finite chains P(·,·|z), used for Theorems A.1-A.3; classical: e.g. Norris, Markov Chains, Theorem 1.10.2

import Mathlib
import Definitions.hex_ce.hex_9e.Def_InterferenceDecision_FiniteChain
import Definitions.hex_f1.hex_b6.Def_InterferenceDecision_Basic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace InterferenceDecision

/-- Irreducible finite Markov chains: the invariant distribution exists and is unique, and the weak law
of large numbers holds from any initial law: `(1/N) ∑_{i<N} f(X_i) →p ∑_x φ(x) f(x)`. -/
theorem fmc_lln_irred {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] (T : Matrix S S ℝ)
    (hT : IsStochastic T) (hirr : IsIrreducible T) (μ : S → ℝ) (hμ : IsProbVec μ) (f : S → ℝ) :
    IsStationaryDist T (stationaryDist T) ∧
      (∀ φ, IsStationaryDist T φ → φ = stationaryDist T) ∧
      ConvInProb (Ω := fun N => Fin N → S)
        (fun N s => (if h : 0 < N then μ (s ⟨0, h⟩) else 1) *
          ∏ i : Fin N, if h : (i : ℕ) + 1 < N then T (s i) (s ⟨i + 1, h⟩) else 1)
        (fun N s => (∑ i, f (s i)) / N) (∑ x, stationaryDist T x * f x) := by sorry

end InterferenceDecision
