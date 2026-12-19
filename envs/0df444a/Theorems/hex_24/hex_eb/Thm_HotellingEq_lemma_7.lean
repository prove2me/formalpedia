-- Prove2me | Theorems.hex_24.hex_eb.Thm_HotellingEq_lemma_7
-- name    : HotellingEq.lemma_7
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:32.31328+00:00
-- url     : https://prove2.me/theorems/24ebb8c6-3188-5fbb-b95a-28e376150c6c
-- title:
--   Lemma 7 — single reflections of s_{i+1} are shadowed by double reflections of s_{i+2}
-- statement:
--   In a Section 3 equilibrium, if y ∈ B(s_{i+1}, Pv) lies in (s_{i−1}, s_i), then some y′ ∈ [y, s_i] lies in B₂(s_{i+2}, Pv).
--
--   Differences from the source:
--   - reading: Section 3 instance I = (Pv, m, F, R) with Pv ⊆ Z+ and F : Pv → Z+ → IntInstance: R ≥ 1 an integer, Pv ⊆ {0, …, R} nonempty, F(p) ≥ 1 for p ∈ Pv; voter measure Σ_p F(p)·δ_p; reason: Z+ read as the nonnegative integers (Appendix D.3, PDF 34; Example 3.1 has a candidate at 0); Pv is the support of the voters, so F ≥ 1 on it
--   - reading: §1.3 and footnote 3: for continuous Pc, deviations keep |s′ − sj| ≥ δ → δ = 0 in Section 3: profiles are distinct points of [0, R] and deviations go to any point of [0, R] \ S (Pc = Icc 0 R); reason: the formal Section 3 instance (PDF 8) says only "distinct points in [0, R]" and its proofs move candidates by arbitrarily small amounts (Claim 8 moves to (x + si)/2)
--   - encoding: strategy profile S = (s1, …, sm) of distinct positions, s1 < ⋯ < sm → a Finset ℝ of card m inside Pc (IsProfile); a candidate is identified with her position and s_{i−1}, s_{i+1} are leftNbr S s, rightNbr S s; reason: candidates are interchangeable and positions distinct; the utility depends only on the positions
--   - encoding: dummy candidates s0 = −∞, s_{m+1} = +∞ (B(±∞, Pv) = B2(±∞, Pv) = ∅) → ⊥ : WithBot ℝ and ⊤ : WithTop ℝ; on a dummy side the region is unbounded and no atom is split; reflection sets of a dummy are empty; reason: ℝ has no ±∞; same utilities
-- source:
--   arXiv:2412.12523v2, Lemma 7, p. 26

import Definitions.hex_63.hex_22.Def_HotellingEq_IntInstance

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Lemma 7 (PDF p. 26): in a sorted PNE, if `y ∈ B(s_{i+1}, Pv)` lies in `(s_{i−1}, s_i)`, then some `y′ ∈ [y, s_i]` lies in `B₂(s_{i+2}, Pv)`. -/
theorem lemma_7 (I : IntInstance) (S : Finset ℝ) (hS : (↑S : Set ℝ) ⊆ I.Pc)
    (hPNE : IsPNE I.μ I.Pc S) :
    ∀ s ∈ S, ∀ y ∈ reflTop I.Pv (rightNbr S s), leftNbr S s < (y : WithBot ℝ) → y < s →
      ∃ y' ∈ Set.Icc y s, y' ∈ refl2Top I.Pv (rightNbr2 S s) := by sorry

end HotellingEq
