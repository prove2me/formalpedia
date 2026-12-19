-- Prove2me | Theorems.hex_40.hex_70.Thm_HotellingEq_claim_7
-- name    : HotellingEq.claim_7
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:41.40847+00:00
-- url     : https://prove2.me/theorems/4070014d-0a6d-56c4-9a2b-2f6fb802f4ea
-- title:
--   Claim 7 (proof of Theorem 3) — Algorithm 1 keeps equilibrium and gains a bit per pass
-- statement:
--   Run Algorithm 1 on a Section 3 equilibrium. After i ≤ m iterations, at least i candidates are on locations in bit(i) and the configuration is an equilibrium; moreover every call of Algorithm 2 terminates within m iterations.
--
--   Differences from the source:
--   - reading: Section 3 instance I = (Pv, m, F, R) with Pv ⊆ Z+ and F : Pv → Z+ → IntInstance: R ≥ 1 an integer, Pv ⊆ {0, …, R} nonempty, F(p) ≥ 1 for p ∈ Pv; voter measure Σ_p F(p)·δ_p; reason: Z+ read as the nonnegative integers (Appendix D.3, PDF 34; Example 3.1 has a candidate at 0); Pv is the support of the voters, so F ≥ 1 on it
--   - reading: §1.3 and footnote 3: for continuous Pc, deviations keep |s′ − sj| ≥ δ → δ = 0 in Section 3: profiles are distinct points of [0, R] and deviations go to any point of [0, R] \ S (Pc = Icc 0 R); reason: the formal Section 3 instance (PDF 8) says only "distinct points in [0, R]" and its proofs move candidates by arbitrarily small amounts (Claim 8 moves to (x + si)/2)
--   - encoding: Algorithms 1 and 2 as printed, and "iteration t" / "iteration of Algorithm 2" → explicit state machines a1After / a1Pass / a2Trace / a2Step on s : ℕ → ℝ (candidate j at s j); iterations are indexed by the number of completed passes; reason: statements about runs of the algorithms need the algorithms as objects
--   - reading: ambiguities of Algorithms 1-2 (PDF 11-12) → min{y ∈ bit(i−1) | y > s} = nextBit (i−1) s; line 7 requires k < m; line 8 sets s_{k+1} then s_k; i increments after every pass; Null = empty max; B2 of an index > m is ∅; z in both sets takes line 10; s_0 = −∞ at line 5; at most m + 1 iterations of Algorithm 2; reason: the only readings under which the printed lines are defined; declared in the definition module
--   - encoding: "is a PNE" for the configuration of a run → IsSortedPNE: s1 < ⋯ < sm in [0, R] and the set {s1, …, sm} is a PNE; reason: a configuration of the algorithms is a profile of m distinct ordered points
--   - generalization: Claim 7 states the count and the equilibrium property → also: every Shift-Left call ends (done) within m iterations; reason: the proof asserts termination (PDF 29, item 3); the added conjunct implies nothing weaker and the printed claim is the first conjunct
-- source:
--   arXiv:2412.12523v2, Claim 7 (proof of Theorem 3), p. 26

import Definitions.hex_c9.hex_c5.Def_HotellingEq_shiftRight

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Claim 7 (proof of Theorem 3, PDF p. 26): after `i` iterations of Algorithm 1 at least `i` candidates are on locations in `bit(i)` and the configuration is a PNE; every Shift-Left call terminates. -/
theorem claim_7 (I : IntInstance) (m : ℕ) (s0 : ℕ → ℝ) (hs0 : IsSortedPNE I m s0) :
    (∀ i ≤ m, i ≤ {j : ℕ | j ∈ Finset.Icc 1 m ∧ (a1After I.Pv I.R m s0 i).s j ∈ bit I.R i}.ncard ∧
        IsSortedPNE I m (a1After I.Pv I.R m s0 i).s) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ m → (a1After I.Pv I.R m s0 (i - 1)).halted = false →
        ∀ k : ℕ, firstOutside I.R (i - 1) m (a1After I.Pv I.R m s0 (i - 1)).s = some k →
          ¬ (k + 1 ≤ m ∧ (a1After I.Pv I.R m s0 (i - 1)).s (k + 1) ≤
              nextBit (i - 1) ((a1After I.Pv I.R m s0 (i - 1)).s k) - epsOf i) →
          nextBit (i - 1) ((a1After I.Pv I.R m s0 (i - 1)).s k) - epsOf i <
              (a1After I.Pv I.R m s0 (i - 1)).s k →
          ∃ n ≤ m, (a2Trace I.Pv m i (epsOf i) (a2Init (a1After I.Pv I.R m s0 (i - 1)).s k
            (nextBit (i - 1) ((a1After I.Pv I.R m s0 (i - 1)).s k))) n).done = true := by sorry

end HotellingEq
