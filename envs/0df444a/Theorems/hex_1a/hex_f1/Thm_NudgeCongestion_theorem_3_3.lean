-- Prove2me | Theorems.hex_1a.hex_f1.Thm_NudgeCongestion_theorem_3_3
-- name    : NudgeCongestion.theorem_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:27:25.657221+00:00
-- url     : https://prove2.me/theorems/1af1e984-5509-554d-8be9-16e79bd94f7f
-- title:
--   Theorem 3.3 — NudgeCapComputation returns the greatest safe nudge capacities
-- statement:
--   There is one absolute constant $K > 0$ such that for every instance — students, programs, desirable matches $Z$, a CNA utility $u$ (increasing, strictly discretely concave, $u \ge 0$), a tie-break, and an oracle $O$ satisfying Assumption 2 — NudgeCapComputation$(O, \bar c)$ terminates at a round $T$ after at most $K\,|P|\,(1 + \sum_{i,j} Z_{ij}) \log(1 + \sum_{i,j} Z_{ij})$ oracle calls, and the returned $C^*$ is safe and satisfies $C^* \le \bar c$. Moreover every safe $C \le \bar c$ satisfies $C \le C^*$ coordinatewise; thus $C^*$ is the unique coordinatewise greatest safe vector bounded by $\bar c$ (any safe $C' \le \bar c$ dominating every safe $C \le \bar c$ equals $C^*$ on $P$).
--
--   Differences from the source:
--   - encoding: capacity vectors C ∈ ℕ^P and binary matrices Z, X → C : J → ℕ read only at programs of P; Z, X as finite sets of their 1-entries (pairs (i, j)); reason: every definition ignores coordinates outside P and X ⊆ Z forces zero load there, so the instances coincide
--   - generalization: Assumption 2: O_j(0) = 1 for all j, and the monotonicity conditions for all programs k ≠ j → O_j(∅) = 1 and both monotonicity conditions required only for programs j, k ∈ P; reason: safety and Algorithm 1 involve only programs of P; the paper's assumption implies this weaker one
--   - reading: CNA(C): the allocation returned with an increasing, strictly discretely concave u : ℕ → ℝ≥0, ties broken by a fixed ordering over allocations → CNA Z C u tb for any u with u ≥ 0, Monotone u, strictly decreasing increments, and any injective rank tb on allocations (first optimum in rank order); reason: the paper fixes one such u and ordering and its results hold for each; the theorem quantifies over all of them
--   - reading: C(t)_j ← largest c ∈ [0, C(t−1)_j] with O_j(CNA(C(t−1)_{−j}, c)) = 1, 'which can be done via binary search' → C(t)_j is the output of an upper-midpoint binary search on [0, C(t−1)_j] that never queries 0; every query is one oracle call; reason: the paper names binary search as the method; under Assumption 2 the predicate is non-increasing and true at 0, so the search returns the largest feasible c
--   - encoding: C* is returned by NudgeCapComputation(O, c̄) → ∃ T, T is the first round ≥ 1 with C(T) = C(T−1), and C* = C(T); reason: termination is part of the conclusion, not a hypothesis
--   - generalization: the constraint oracle O of Definition 2 (expectation oracle) → any oracle O : allocations → programs → Bool satisfying Assumption 2; reason: the algorithm's input is 'Constraint oracle O' and the proof uses only Assumption 2; the expectation oracle is a special case
--   - encoding: O(|P| (1 + Σ Z_ij) log(1 + Σ Z_ij)) oracle calls → ∃ K > 0 chosen before all instances (students and programs in Type), with oracleCalls ≤ K·|P|·(1 + |Z|)·log(1 + |Z|); reason: O(·) is one absolute constant uniform over instances; every finite instance is isomorphic to one in Type
--   - encoding: C* is the unique coordinatewise greatest safe vector bounded by c̄ → C* is safe, C* ≤ c̄, every safe C ≤ c̄ is ≤ C*, and any safe C' ≤ c̄ with that property equals C* on P; reason: vectors of ℕ^P are compared on P; this spells out 'greatest' and 'unique'
-- source:
--   arXiv:2610.08275v1, Theorem 3.3, p. 10 (PDF 11)

import Mathlib
import Definitions.hex_c1.hex_91.Def_NudgeCongestion_CNA
import Definitions.hex_fe.hex_b6.Def_NudgeCongestion_NudgeCapComputation

namespace NudgeCongestion

/-- Theorem 3.3 (arXiv:2610.08275v1, p. 10).  There is one absolute constant `K > 0` such that,
for every instance (students, programs, `Z`, a CNA utility `u`, a tie-break, and an oracle `O`
satisfying Assumption 2), NudgeCapComputation(O, c̄) terminates at some round `T` after at most
`K · |P| · (1 + ∑_{i,j} Z_ij) · log(1 + ∑_{i,j} Z_ij)` oracle calls; the returned `C*` is safe and
bounded by `c̄`; every safe `C ≤ c̄` satisfies `C ≤ C*` on `P`; and so `C*` is the unique
coordinatewise greatest safe vector bounded by `c̄`. -/
theorem theorem_3_3 :
    ∃ K : ℝ, 0 < K ∧
      ∀ (S J : Type) [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]
        (Z : Finset (S × J)) (u : ℕ → ℝ) (tb : TieBreak S J)
        (O : Finset (S × J) → J → Bool),
        IsCNAUtility u → Assumption2 Z u tb O →
        ∃ T : ℕ, IsStopRound Z u tb O (cbar Z) T ∧
          (oracleCalls Z u tb O (cbar Z) T : ℝ) ≤
            K * (elig Z).card * (1 + (Z.card : ℝ)) * Real.log (1 + (Z.card : ℝ)) ∧
          IsSafeCap Z u tb O (capIter Z u tb O (cbar Z) T) ∧
          capLE Z (capIter Z u tb O (cbar Z) T) (cbar Z) ∧
          (∀ C : J → ℕ, capLE Z C (cbar Z) → IsSafeCap Z u tb O C →
            capLE Z C (capIter Z u tb O (cbar Z) T)) ∧
          (∀ C' : J → ℕ, IsSafeCap Z u tb O C' → capLE Z C' (cbar Z) →
            (∀ C : J → ℕ, capLE Z C (cbar Z) → IsSafeCap Z u tb O C → capLE Z C C') →
            ∀ j ∈ elig Z, C' j = capIter Z u tb O (cbar Z) T j) := by sorry

end NudgeCongestion
