-- Prove2me | Theorems.hex_43.hex_4f.Thm_FairCoreImputations_theorem_10_v2
-- name    : FairCoreImputations.theorem_10_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:52:12.683392+00:00
-- url     : https://prove2.me/theorems/434f693a-3bf3-5ac6-af67-0cb38ac1e215
-- title:
--   Theorem 10 — Algorithm 2 computes the leximax core imputation in strongly polynomial time (corrected: a zero-profit rule is added to Algorithm 2; leximax = lexicographically smallest)
-- statement:
--   There is an absolute constant $C$ such that for every assignment game and every initial state of Algorithm 2, taken with the zero-profit rule described below: (1) Algorithm 2 has no infinite run; (2) every reachable state from which no step is possible has halted, and its imputation is the leximax core imputation (decreasingly sorted essential profits, lexicographically smallest over the core); (3) every run prefix of $k$ steps costs at most $C\,m\,n^3$ in the cost model `runCost`; (4) for rational inputs all profits and clock values are rational of bit size at most $C(L+1)^C$.
--
--   Differences from the source:
--   - correction: Definition 11: leximax = the lexicographically largest decreasingly sorted list → the lexicographically smallest one; reason: typo: the introduction (PDF 2: 'minimizing the largest share, then the second largest') and Examples 1 and 3 (leximax maximum 70 < leximin maximum 100) fix 'smallest'; with 'largest' the notion would maximize the top profit, which Algorithm 2 does not do
--   - correction: Algorithm 2, Step 2(a): '∃C ∈ Bin s.t. min(C) = Ω' → max(C) = Ω; reason: typo: Section 9 item 3 says Definition 23 (max(C)) replaces Definition 18 (min(C)); with min(C) a Bin component would never meet the lowered clock at its maximum
--   - reading: Max-Sub1/2/3, valid components and legitimate edges 'change appropriately' → the same rules with max(C), the lowered clock and the decreasing side of Algorithm 2; reason: Section 9 items 3–5 give only the substitutions
--   - reading: the steps the pseudocode leaves open: the scope of the Step 2(d) cleanup, Min-Sub1's set S ('C_i has min in right(C_i)'), Min-Sub3 ('p together with the edge (i, j)', silent on the Frozen or Fully-Repaired component C′), and whether a legitimate edge may join a component to itself → the cleanup removes every subpar T-edge with an endpoint in Bin, S also contains descendants with min on both sides, Min-Sub3 also contains C′ (which keeps its status), and a legitimate edge joins two different components (FairCoreImputations.Algorithm); reason: these readings keep every Bin component a single fundamental component and keep Frozen components in Frozen (Figure 3, Section 7.4); a descendant with min on both sides left out of S would return to Bin and be reactivated and fully repaired at the same clock value, so no profit changes
--   - encoding: 'strongly polynomial; in particular, in time O(mn^3)' → an absolute C with runCost a k ≤ C·m·n^3 for every run prefix of k steps, and bit size ≤ C·(L+1)^C for every profit and clock value when the weights and the initial imputation are rational; reason: the paper fixes no machine model: runCost charges Section 7.1's 2m + n_E matching calls at n^3 operations each [Kuh55] and m + n operations per event or clock step; both clauses of 'strongly polynomial' are stated
--   - generalization: rational weights → real weights for clauses (1)–(3); reason: rational instances are a special case
--   - encoding: graphs on arbitrary finite vertex sets → finite types in Type (universe 0); reason: every finite instance has an isomorphic copy there
--   - encoding: graph G = (U, V, E) with positive edge weights → matrix a : U → V → ℝ, a ≥ 0, with E = {(i, j) | a i j > 0}; reason: a bijection between instances (a = w on E, 0 off E); pairs of weight 0 change no matching weight
--   - correction: Algorithm 2 (Section 9) has no step for a decreasing profit that reaches $0$ → a zero-profit rule is added: when an Active essential vertex whose profit is decreasing has profit $0$, the smallest sub-component containing the root component and the fundamental component of that vertex moves to Frozen, the remaining fundamental components return to Bin, and the clock stops at such a state (`FairCoreImputations_Leximax_v2`); reason: as printed, Algorithm 2 can output a vector with a negative entry: for $w(u_0v_0)=3$, $w(u_0v_1)=3$, $w(u_1v_1)=1$ and the start $(2,0;1,1)$, which is the leximax core imputation, it merges the two components through $u_0v_1$, lowers $u_0$ and $u_1$ together and halts at $(\tfrac32,-\tfrac12;\tfrac32,\tfrac32)$. The rule is the analogue of Step 2(c)(v), with the constraint $u_i\ge0$ in the role of the edge to a Frozen component. It is not in the paper.
--   - reading: legitimate edges and the order of simultaneous events → as in `FairCoreImputations_Algorithm_v2`: an edge to an Active component is legitimate only if that component is rotated the opposite way (Section 7.2, p. 21; Section 7.3 item 1, p. 22), and Steps 2(b), 2(c) and the zero-profit rule fire only when no Bin component has $\max(C)=\Omega$ (pseudocode order; proof of Lemma 9, p. 27); reason: the first version of the transition system accepted an edge between two Active components rotated the same way, which is how `theorem_10` was disproved.
--
--   **Formalization Note.** This statement supersedes `FairCoreImputations.theorem_10`. The disproof of that statement used a legitimate edge that the paper does not allow; with that repaired, Algorithm 2 as printed still fails on the instance above, so the zero-profit rule is added as a correction of the source.
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Theorem 10, p. 32 (PDF 33)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic
import Definitions.hex_27.hex_d6.Def_FairCoreImputations_Algorithm
import Definitions.hex_42.hex_cf.Def_FairCoreImputations_Algorithm_v2
import Definitions.hex_71.hex_94.Def_FairCoreImputations_Leximax_v2

namespace FairCoreImputations

open Finset AssignmentGame.CoreLP

/-- Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Theorem 10,
p. 32 (PDF 33): Algorithm 2 computes the leximax core imputation in strongly polynomial time;
in particular, in time `O(m n³)`.

**Formalization Note.** Algorithm 2 is `LeximaxStep_v2` (the same transition system as
Algorithm 1 with the clock lowered, `max(C)` of Definition 23 for `min(C)`, opposite rotations,
Max-Sub1/2/3; Step 2(a) of the printed pseudocode says `min(C) = Ω`, read as `max(C) = Ω` per
Section 9 item 3). Correctness for every run from every initial state: no infinite run, and a
reachable state with no further step has halted with the leximax core imputation
(Definition 11 with "lexicographically smallest", the repaired reading). Complexity, with the
cost model and the absolute constant `C` of Theorem 9: (1) `runCost ≤ C · m · n³` for every run
prefix; (2) polynomial bit sizes of all profits and clock values for rational inputs.

**Changes from `theorem_10`.** The transition system is `LeximaxStep_v2`. (i) Legitimate
edges and the order of simultaneous events are those of `FairCoreImputations_Algorithm_v2`, as
for `theorem_8_v2`. (ii) Correction to the source: Algorithm 2 as printed has no step for a
decreasing profit that reaches `0`, and can output a vector with a negative entry
(`w(u₀v₀) = 3`, `w(u₀v₁) = 3`, `w(u₁v₁) = 1`, start `(2, 0; 1, 1)`, output
`(3/2, -1/2; 3/2, 3/2)`). `LeximaxStep_v2` adds a zero-profit rule, the analogue of
Step 2(c)(v): the sub-component between the root and the vertex at `0` is frozen. This statement
supersedes `FairCoreImputations.theorem_10`. -/
theorem theorem_10_v2 : ∃ C : ℕ, ∀ (U V : Type) [Fintype U] [Fintype V] (a : U → V → ℝ),
    (∀ i j, 0 ≤ a i j) → ∀ s0 : AlgState U V, IsInitial .down a s0 →
    (¬ ∃ f : ℕ → AlgState U V, f 0 = s0 ∧ ∀ n, LeximaxStep_v2 a (f n) (f (n + 1))) ∧
    (∀ s, Relation.ReflTransGen (LeximaxStep_v2 a) s0 s → (¬ ∃ s', LeximaxStep_v2 a s s') →
      Halted s ∧ IsLeximaxCore a s.pay) ∧
    ∀ (f : ℕ → AlgState U V) (k : ℕ), f 0 = s0 →
      (∀ t < k, LeximaxStep_v2 a (f t) (f (t + 1))) →
      runCost a k ≤ C * numEdges a * numVertices U V ^ 3 ∧
      ∀ (aq : U → V → ℚ) (p0 : (U → ℚ) × (V → ℚ)), (∀ i j, a i j = (aq i j : ℝ)) →
        s0.pay = ((fun i => (p0.1 i : ℝ)), (fun j => (p0.2 j : ℝ))) →
        ∀ t ≤ k,
          (∀ x, ∃ q : ℚ, profit (f t).pay x = (q : ℝ) ∧
            bitSize q ≤ C * (inputBitSize aq p0 + 1) ^ C) ∧
          ∃ q : ℚ, (f t).clock = (q : ℝ) ∧ bitSize q ≤ C * (inputBitSize aq p0 + 1) ^ C := by sorry

end FairCoreImputations
