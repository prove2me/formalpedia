-- Prove2me | Theorems.hex_19.hex_c2.Thm_ProperEqExtensive_theorem_3_3
-- name    : ProperEqExtensive.theorem_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:02:43.540634+00:00
-- url     : https://prove2.me/theorems/19c2dd69-bd2c-5806-94e5-d4bad5be7708
-- title:
--   Theorem 3.3 — the promise problem "P2 plays 0 in every proper equilibrium vs plays 1 in every proper equilibrium" is NP-hard and coNP-hard
-- statement:
--   Consider the promise decision problem: given a two-player identical-interest polytope game in which player 1's strategy set $X$ is given by explicit linear constraints $Ax\le b$ and player 2's pure strategy set is $\{0,1\}$, decide whether player 2 deterministically plays $0$ in every normal-form proper equilibrium (YES) or deterministically plays $1$ in every normal-form proper equilibrium (NO), promised that one of the two holds. This problem is NP-hard and coNP-hard under polynomial-time many-one reductions.
--
--   Differences from the source:
--   - encoding: a two-player identical-interest polytope game with X given by explicit linear constraints → a binary code of rational (A, b) and one multilinear arithmetic circuit u(x, y) (player-block multilinear, one output), valid when {Ax ≤ b} is nonempty and bounded; reason: §2.2.2 gives polytopes by explicit constraints and utilities by multilinear circuits; identical interest = one utility for both players
--   - reading: P2 deterministically plays 0 (1) in every normal-form proper equilibrium → every proper-equilibrium point has y = 0 (y = 1), y being player 2's probability of pure strategy 1; reason: equivalent: y = λ₂(1)
--   - reading: NP-hard and coNP-hard → PromiseNPHard and PromiseCoNPHard for (YES, NO), with the published CookPvsNP machine model; reason: standard many-one hardness of promise problems
-- source:
--   Zhang, Anagnostides, Fragkia, Balcan and Sandholm, The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games, arXiv:2602.10096v1, Theorem 3.3, p. 8 (PDF 10)

import Mathlib
import Definitions.hex_86.hex_42.Def_ProperEqExtensive_Hard

namespace ProperEqExtensive

/-- arXiv:2602.10096v1, Theorem 3.3, p. 8 (PDF 10): the promise decision problem — given a
two-player identical-interest polytope game in which player 1's strategy set `X` is given by
explicit linear constraints and player 2's pure strategy set is `{0, 1}`, decide whether player 2
deterministically plays `0` in every normal-form proper equilibrium or deterministically plays `1`
in every normal-form proper equilibrium, promised that one of the two holds — is NP-hard and
coNP-hard. -/
theorem theorem_3_3 :
    PromiseNPHard thm33Yes thm33No ∧ PromiseCoNPHard thm33Yes thm33No := by sorry

end ProperEqExtensive
