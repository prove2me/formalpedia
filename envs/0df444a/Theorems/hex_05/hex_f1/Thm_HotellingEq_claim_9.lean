-- Prove2me | Theorems.hex_05.hex_f1.Thm_HotellingEq_claim_9
-- name    : HotellingEq.claim_9
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:53.391369+00:00
-- url     : https://prove2.me/theorems/05f15b8d-3ce4-56da-8d0a-01fdadd71582
-- title:
--   Claim 9 (proof of Lemma 7) — a reflection of s_{i+2} in [s_{i+1} − γ, s_{i+1})
-- statement:
--   In the context of the proof of Lemma 7 (S a Section 3 equilibrium, y = fr(s_{i+1}, p) ∈ (s_{i−1}, s_i) for some p ∈ Pv, γ = s_i − y), there is q ∈ Pv with fr(s_{i+2}, q) ∈ [s_{i+1} − γ, s_{i+1}); in particular s_{i+2} is a real candidate.
--
--   Differences from the source:
--   - encoding: a statement inside a proof → the proof's context as explicit hypotheses; reason: the claim is only meaningful in that context
--   - reading: Section 3 instance I = (Pv, m, F, R) with Pv ⊆ Z+ and F : Pv → Z+ → IntInstance: R ≥ 1 an integer, Pv ⊆ {0, …, R} nonempty, F(p) ≥ 1 for p ∈ Pv; voter measure Σ_p F(p)·δ_p; reason: Z+ read as the nonnegative integers (Appendix D.3, PDF 34; Example 3.1 has a candidate at 0); Pv is the support of the voters, so F ≥ 1 on it
--   - reading: §1.3 and footnote 3: for continuous Pc, deviations keep |s′ − sj| ≥ δ → δ = 0 in Section 3: profiles are distinct points of [0, R] and deviations go to any point of [0, R] \ S (Pc = Icc 0 R); reason: the formal Section 3 instance (PDF 8) says only "distinct points in [0, R]" and its proofs move candidates by arbitrarily small amounts (Claim 8 moves to (x + si)/2)
--   - encoding: strategy profile S = (s1, …, sm) of distinct positions, s1 < ⋯ < sm → a Finset ℝ of card m inside Pc (IsProfile); a candidate is identified with her position and s_{i−1}, s_{i+1} are leftNbr S s, rightNbr S s; reason: candidates are interchangeable and positions distinct; the utility depends only on the positions
--   - encoding: dummy candidates s0 = −∞, s_{m+1} = +∞ (B(±∞, Pv) = B2(±∞, Pv) = ∅) → ⊥ : WithBot ℝ and ⊤ : WithTop ℝ; on a dummy side the region is unbounded and no atom is split; reflection sets of a dummy are empty; reason: ℝ has no ±∞; same utilities
-- source:
--   arXiv:2412.12523v2, Claim 9 (proof of Lemma 7), p. 27

import Definitions.hex_63.hex_22.Def_HotellingEq_IntInstance

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Claim 9 (proof of Lemma 7, PDF p. 27): with `y = fr(s_{i+1}, p) ∈ (s_{i−1}, s_i)` and `γ = s_i − y`, some `q ∈ Pv` has `fr(s_{i+2}, q) ∈ [s_{i+1} − γ, s_{i+1})`. -/
theorem claim_9 (I : IntInstance) (S : Finset ℝ) (hS : (↑S : Set ℝ) ⊆ I.Pc)
    (hPNE : IsPNE I.μ I.Pc S) (s : ℝ) (hs : s ∈ S) (t : ℝ) (ht : rightNbr S s = (t : WithTop ℝ))
    (y : ℝ) (p : ℕ) (hp : p ∈ I.Pv) (hy : fr t (p : ℝ) = y) (hyl : leftNbr S s < (y : WithBot ℝ))
    (hys : y < s) :
    ∃ q ∈ I.Pv, ∃ u : ℝ, rightNbr S t = (u : WithTop ℝ) ∧
      fr u (q : ℝ) ∈ Set.Ico (t - (s - y)) t := by sorry

end HotellingEq
