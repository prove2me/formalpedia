-- Prove2me | solution 1 for PrimeEndings.R25_next_prime
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T17:04:32.893937+00:00
-- url     : https://prove2.me/submissions/5b37ea10-835c-408d-8355-e057d7b25cfa

import Mathlib
import Definitions.hex_0d.hex_9e.Def_Paper_Defs_Defs

namespace LastDigitPaper
end LastDigitPaper
namespace PrimeEndings
end PrimeEndings
namespace UniversalVanishing
end UniversalVanishing
namespace ZeroCriteria
end ZeroCriteria
namespace analyticOrderAt
end analyticOrderAt
namespace prime_mod30
end prime_mod30
namespace primesSpec
end primesSpec
namespace LastDigitPaper.Contour
end LastDigitPaper.Contour
namespace LastDigitPaper.Moments
end LastDigitPaper.Moments
namespace LastDigitPaper.Series
end LastDigitPaper.Series
namespace LastDigitPaper.Zeta
end LastDigitPaper.Zeta
namespace PrimeEndings.Digits
end PrimeEndings.Digits
namespace PrimeEndings.Wheel30
end PrimeEndings.Wheel30
namespace PrimeEndings.ZetaBridge
end PrimeEndings.ZetaBridge
namespace UniversalVanishing.ContourBounds
end UniversalVanishing.ContourBounds
namespace UniversalVanishing.ExplicitFormula
end UniversalVanishing.ExplicitFormula
namespace UniversalVanishing.Normalization
end UniversalVanishing.Normalization
namespace UniversalVanishing.PrimeConnections
end UniversalVanishing.PrimeConnections
namespace ZeroCriteria.onCriticalLine_of_riemannHypothesis
end ZeroCriteria.onCriticalLine_of_riemannHypothesis
namespace LastDigitPaper.Contour.ClosedRectangle
end LastDigitPaper.Contour.ClosedRectangle
namespace LastDigitPaper.Contour.IsSievePrime
end LastDigitPaper.Contour.IsSievePrime
namespace LastDigitPaper.Contour.OpenRectangle
end LastDigitPaper.Contour.OpenRectangle
namespace LastDigitPaper.Contour.correctionPoint
end LastDigitPaper.Contour.correctionPoint
namespace LastDigitPaper.Contour.twoPiIInv
end LastDigitPaper.Contour.twoPiIInv
namespace LastDigitPaper.Moments.Admissibility
end LastDigitPaper.Moments.Admissibility
namespace LastDigitPaper.Moments.D40Continuation
end LastDigitPaper.Moments.D40Continuation
namespace LastDigitPaper.Moments.auxiliary
end LastDigitPaper.Moments.auxiliary
namespace LastDigitPaper.Moments.auxiliaryCorrectionIndices
end LastDigitPaper.Moments.auxiliaryCorrectionIndices
namespace LastDigitPaper.Moments.factor
end LastDigitPaper.Moments.factor
namespace LastDigitPaper.Moments.finiteD40
end LastDigitPaper.Moments.finiteD40
namespace LastDigitPaper.Moments.principalPoles
end LastDigitPaper.Moments.principalPoles
namespace LastDigitPaper.Moments.residuePoles
end LastDigitPaper.Moments.residuePoles
namespace LastDigitPaper.Series.copLambda
end LastDigitPaper.Series.copLambda
namespace LastDigitPaper.Series.residueD
end LastDigitPaper.Series.residueD
namespace LastDigitPaper.Series.zetaLocal
end LastDigitPaper.Series.zetaLocal
namespace PrimeEndings.Wheel30.survives
end PrimeEndings.Wheel30.survives
namespace UniversalVanishing.ExplicitFormula.normalizedPsi
end UniversalVanishing.ExplicitFormula.normalizedPsi
namespace UniversalVanishing.ExplicitFormula.zeroTerm
end UniversalVanishing.ExplicitFormula.zeroTerm
namespace UniversalVanishing.PrimeConnections.coprimePsi
end UniversalVanishing.PrimeConnections.coprimePsi
namespace UniversalVanishing.PrimeConnections.psiSelect
end UniversalVanishing.PrimeConnections.psiSelect
namespace UniversalVanishing.PrimeConnections.residuePsi
end UniversalVanishing.PrimeConnections.residuePsi
namespace UniversalVanishing.PrimeConnections.truncatedD10
end UniversalVanishing.PrimeConnections.truncatedD10
namespace UniversalVanishing.PrimeConnections.truncatedResidueD
end UniversalVanishing.PrimeConnections.truncatedResidueD
namespace LastDigitPaper.Moments.Admissibility.correctionIndexSet
end LastDigitPaper.Moments.Admissibility.correctionIndexSet
namespace LastDigitPaper.Moments.Admissibility.correctionIndices
end LastDigitPaper.Moments.Admissibility.correctionIndices

open PrimeEndings

/-!
# Primes in the residue classes 1, 3, 7, 9 (mod 10)

Main results:
* `prime_ending`: every prime `p > 5` satisfies `p % 10 ∈ {1, 3, 7, 9}`.
* `prime_mod30`: every prime `p > 5` is coprime to 30 (the mod-30 wheel loses no prime).
* `removed_not_prime`: no `n > 5` with `n % 10 ∈ {0, 2, 4, 5, 6, 8}` is prime.
* `smallest_factor_le_sqrt`: a composite `n` has `minFac n ^ 2 ≤ n`, so sieving by primes up to
  `√x` suffices.
* `survives_iff`, `mem_primesSpec`: the sieve rule on the 40% keeps exactly the primes above 5,
  and the reference sieve `primesSpec x` lists exactly the primes up to `x`.
* `survivor_count`: for every `x ≥ 5`, the survivors of the sieve on the 40% plus 2, 3, 5 number
  exactly `π(x)`; `prime_count_100`, `prime_count_1000`: Lean's kernel runs the method and obtains
  `π(100) = 25` and `π(1000) = 168`.
* `infinitely_many_ending`: infinitely many primes end in each of 1, 3, 7 and 9 (Dirichlet).
* `sqrt_rule`, `square_not_prime`, `square_needs_p`: sieving by the primes up to `√x` is enough,
  and each prime is needed from its square on.
* `three_seven_enough`, `three_seven_fails_at_121`: on the 40%, 3 and 7 alone leave exactly the
  primes up to 120, and first fail at 121 = 11 × 11.
* `mul_coprime_ten`, `multiplier_range`, `window_sieve`: the sieve on any window `[a, b]`,
  started at `max p ⌈a/p⌉` for each sieving prime, keeps exactly the primes in `[max a 6, b]`.
* `known_primes_reach`, `bootstrap`, `known_primes_not_enough`: the primes up to `Y` decide every
  number up to `Y²`, so the sieve finds each prime before it needs it; but no fixed, finite list
  of primes is enough forever.
* `prime_alive`, `next_pickup_prime`, `stop_rule`: the sieve as a pick-up loop. The smallest number
  still standing above the last prime picked up is always the next prime (only 5 is skipped), no
  prime is ever removed, and once `p * p > x` everything still standing up to `x` is prime.

Computation: `report a b g` lists the primes in `[a, b]` together with summary statistics.
Windows with `√b ≤ 2·10⁶` are sieved exactly. Larger windows are pre-sieved by all primes up to
`2·10⁶` and the survivors are tested with Miller-Rabin on the first 20 prime bases; this is
deterministic for `n < ψ₁₃ = 3,317,044,064,679,887,385,961,981` (Sorenson and Webster,
Math. Comp. 2017) and probabilistic above it.
-/

/-! ## Theorems -/













/-! ## Sieve correctness -/











/-! ## The method counts the primes exactly -/



/-! ## Exact prime counts, computed by Lean's kernel through the method

`survivor_count` turns a count of survivors into a value of `π(x)`. Lean's kernel performs the
counts below itself, using `SurvivesBelow`, the same survival rule with divisors tested only below
a bound `B` (equivalent to `Survives` for `n < B * B`, by `survivesBelow_iff`). -/














/-! ## Step 11: the square-root rule, and the sieve with 3 and 7 -/



















/-! ## The sieve on an arbitrary window `[a, b]` -/









/-! ## How far the primes we already know can reach -/







/-! ## The pick-up loop

The sieve as a loop: start with the kept numbers (above 5, ending in 1, 3, 7, 9); pick up a prime
`p`, remove `p * p` and then `p * k` for every larger `k` ending in 1, 3, 7, 9; the next prime to
pick up is the smallest number still standing above `p`; stop when `p * p > x`. -/























/-! ## Candidate set -/

-- The candidate predicate and closed-form count are in `Paper.Defs`.













/-!
## Claim-specific forced-digit and survival interfaces
-/


open Digits

theorem pe_h_cop10 (n : ℕ) : Nat.Coprime n 10 ↔ ¬ 2 ∣ n ∧ ¬ 5 ∣ n := by
  constructor
  · intro h
    refine ⟨fun h2 => ?_, fun h5 => ?_⟩
    · exact absurd (Nat.Coprime.coprime_dvd_left h2 h) (by decide)
    · exact absurd (Nat.Coprime.coprime_dvd_left h5 h) (by decide)
  · rintro ⟨h2, h5⟩
    have a : Nat.Coprime n 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2).symm
    have b : Nat.Coprime n 5 := ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h5).symm
    show Nat.Coprime n (2 * 5)
    exact Nat.Coprime.mul_right a b

theorem pe_h_prime_alive (P n : ℕ) (hp : n.Prime) (h5 : 5 < n) : PrimeEndings.Alive P n := by
  unfold PrimeEndings.Alive
  refine ⟨h5, ?_, ?_⟩
  · rw [pe_h_cop10]
    exact ⟨fun h => by rcases hp.eq_one_or_self_of_dvd 2 h with h' | h' <;> omega,
           fun h => by rcases hp.eq_one_or_self_of_dvd 5 h with h' | h' <;> omega⟩
  · intro q k hq hq3 _ _ _ hqk hqkn
    rcases hp.eq_one_or_self_of_dvd q ⟨k, hqkn.symm⟩ with h' | h'
    · omega
    · rw [← h'] at hqkn
      have := Nat.mul_le_mul (le_refl q) (show 3 ≤ k by omega)
      omega

theorem pe_h_split (n : ℕ) (h5 : 5 < n) (hc : Nat.Coprime n 10) (hnp : ¬ n.Prime) :
    ∃ k, n.minFac.Prime ∧ 3 ≤ n.minFac ∧ n.minFac ≠ 5 ∧ Nat.Coprime k 10 ∧ n.minFac ≤ k ∧
      n.minFac * k = n ∧ n.minFac * n.minFac ≤ n := by
  have hm := Nat.minFac_prime (show n ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
  rw [pow_two] at hsq
  obtain ⟨k, hk⟩ := Nat.minFac_dvd n
  obtain ⟨h2, h5'⟩ := (pe_h_cop10 n).mp hc
  have hq2 : n.minFac ≠ 2 := fun h => h2 (by rw [← h]; exact Nat.minFac_dvd n)
  have hq5 : n.minFac ≠ 5 := fun h => h5' (by rw [← h]; exact Nat.minFac_dvd n)
  have hq3 : 3 ≤ n.minFac := by have := hm.two_le; omega
  have hkc : Nat.Coprime k 10 :=
    Nat.Coprime.coprime_dvd_left ⟨n.minFac, by rw [mul_comm]; exact hk⟩ hc
  have hqk : n.minFac ≤ k := by
    by_contra hcon
    push_neg at hcon
    have := Nat.mul_le_mul (le_refl n.minFac) (show k + 1 ≤ n.minFac by omega)
    rw [mul_add, mul_one] at this
    omega
  exact ⟨k, hm, hq3, hq5, hkc, hqk, hk.symm, hsq⟩


theorem solution (P n : ℕ) (hP : 3 ≤ P) (hPn : P < n) (ha : Alive P n)
    (hmin : ∀ m, P < m → m < n → ¬ Alive P m) :
    n.Prime ∧ ∀ q, q.Prime → P < q → q < n → q = 5 := by
  have hq4 : ∀ q, q.Prime → q ≠ 4 := fun q hq h => by rw [h] at hq; norm_num at hq
  constructor
  · by_contra hnp
    have ha' := ha
    unfold Alive at ha'
    obtain ⟨h5, hc, h⟩ := ha'
    obtain ⟨k, hm, hq3, hq5, hkc, hqk, hk, hsq⟩ := pe_h_split n h5 hc hnp
    by_cases hqP : n.minFac ≤ P
    · exact h n.minFac k hm hq3 hq5 hqP hkc hqk hk
    · push_neg at hqP
      have h4 := hq4 _ hm
      have hlt : n.minFac < n := by
        have := Nat.mul_le_mul (le_refl n.minFac) (show 2 ≤ n.minFac by omega)
        omega
      exact hmin n.minFac hqP hlt (pe_h_prime_alive P _ hm (by omega))
  · intro q hq hPq hqn
    by_contra hne
    have h4 := hq4 _ hq
    exact hmin q hPq hqn (pe_h_prime_alive P q hq (by omega))
