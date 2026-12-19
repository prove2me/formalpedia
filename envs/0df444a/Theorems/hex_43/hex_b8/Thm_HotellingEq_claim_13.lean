-- Prove2me | Theorems.hex_43.hex_b8.Thm_HotellingEq_claim_13
-- name    : HotellingEq.claim_13
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:17.62539+00:00
-- url     : https://prove2.me/theorems/43b8ab6a-9c5a-5954-aa4d-1d091d5f6d13
-- title:
--   Claim 13 (proof of Claim 7) — x lies in [s_k, s_{k+2}]
-- statement:
--   If S_t (the profile after t iterations of Algorithm 1 run on a Section 3 equilibrium) is an equilibrium, then at iteration t + 1 (with k ≠ Null) x ∈ [s_k, s_{k+2}], where s_{k+2} = +∞ if k + 2 > m.
--
--   Differences from the source:
--   - reading: Section 3 instance I = (Pv, m, F, R) with Pv ⊆ Z+ and F : Pv → Z+ → IntInstance: R ≥ 1 an integer, Pv ⊆ {0, …, R} nonempty, F(p) ≥ 1 for p ∈ Pv; voter measure Σ_p F(p)·δ_p; reason: Z+ read as the nonnegative integers (Appendix D.3, PDF 34; Example 3.1 has a candidate at 0); Pv is the support of the voters, so F ≥ 1 on it
--   - reading: §1.3 and footnote 3: for continuous Pc, deviations keep |s′ − sj| ≥ δ → δ = 0 in Section 3: profiles are distinct points of [0, R] and deviations go to any point of [0, R] \ S (Pc = Icc 0 R); reason: the formal Section 3 instance (PDF 8) says only "distinct points in [0, R]" and its proofs move candidates by arbitrarily small amounts (Claim 8 moves to (x + si)/2)
--   - encoding: Algorithms 1 and 2 as printed, and "iteration t" / "iteration of Algorithm 2" → explicit state machines a1After / a1Pass / a2Trace / a2Step on s : ℕ → ℝ (candidate j at s j); iterations are indexed by the number of completed passes; reason: statements about runs of the algorithms need the algorithms as objects
--   - reading: ambiguities of Algorithms 1-2 (PDF 11-12) → min{y ∈ bit(i−1) | y > s} = nextBit (i−1) s; line 7 requires k < m; line 8 sets s_{k+1} then s_k; i increments after every pass; Null = empty max; B2 of an index > m is ∅; z in both sets takes line 10; s_0 = −∞ at line 5; at most m + 1 iterations of Algorithm 2; reason: the only readings under which the printed lines are defined; declared in the definition module
--   - encoding: "is a PNE" for the configuration of a run → IsSortedPNE: s1 < ⋯ < sm in [0, R] and the set {s1, …, sm} is a PNE; reason: a configuration of the algorithms is a profile of m distinct ordered points
--   - encoding: dummy candidates s0 = −∞, s_{m+1} = +∞ (B(±∞, Pv) = B2(±∞, Pv) = ∅) → ⊥ : WithBot ℝ and ⊤ : WithTop ℝ; on a dummy side the region is unbounded and no atom is split; reflection sets of a dummy are empty; reason: ℝ has no ±∞; same utilities
-- source:
--   arXiv:2412.12523v2, Claim 13 (proof of Claim 7), p. 28

import Definitions.hex_c9.hex_c5.Def_HotellingEq_shiftRight

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Claim 13 (proof of Claim 7, PDF p. 28): if `S_t` is a PNE, then at iteration `t + 1` of Algorithm 1, `x ∈ [s_k, s_{k+2}]` (`s_{k+2} = +∞` if `k + 2 > m`). -/
theorem claim_13 (I : IntInstance) (m : ℕ) (s0 : ℕ → ℝ) (hs0 : IsSortedPNE I m s0) (t : ℕ) (htm : t + 1 ≤ m) (S : ℕ → ℝ) (hS : S = (a1After I.Pv I.R m s0 t).s)
    (hnh : (a1After I.Pv I.R m s0 t).halted = false) (hSP : IsSortedPNE I m S) (k : ℕ)
    (hk : firstOutside I.R t m S = some k) :
    S k ≤ nextBit t (S k) ∧ ((nextBit t (S k) : ℝ) : WithTop ℝ) ≤ sTop m S (k + 2) := by sorry

end HotellingEq
