-- Prove2me | Theorems.hex_33.hex_41.Thm_HotellingEq_lemma_3
-- name    : HotellingEq.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:30.380492+00:00
-- url     : https://prove2.me/theorems/3341154b-08f7-55b5-9fab-2f5dae7f0d87
-- title:
--   Lemma 3 — the table of Algorithm 5 characterizes partial equilibria
-- statement:
--   For the table filled by Algorithms 4 and 5 on (Pc, m) with the oracle for F, every cell with i ∈ [m], s_{i−1} < s_i < s_{i+1} (s_{i−1} = −∞ iff i = 1, s_{i+1} = +∞ iff i = m) and min-u, max-d ∈ V satisfies T = 1 iff min-u ≥ max-d and there are s_{i+2} < ⋯ < s_m in Pc such that, for S′ = {s_{i−1}, …, s_m}: (a) each s_j, j ≥ i, is a best response between its neighbours; (b) each such candidate gets at least min-u; (c) a new candidate at any p ∈ Pc \ S′ with p ≥ s_{i−1} gets at most max-d.
--
--   Differences from the source:
--   - encoding: voters: a measure F on [0, R]; F(a, b) is the voter mass of the closed interval [a, b] → VoterMeasure R: a finite Borel measure μ on ℝ with μ([0, R]ᶜ) = 0 and R > 0; F(a, b) = μ(Icc a b); reason: Lean convention for a voter distribution on [0, R]; same instances
--   - encoding: Pc ⊆ Z+ a finite set of candidate positions → Pc : Finset ℕ, cast to reals (PcR Pc); reason: Z+ read as the nonnegative integers; same instances
--   - encoding: dummy candidates s0 = −∞, s_{m+1} = +∞ (B(±∞, Pv) = B2(±∞, Pv) = ∅) → ⊥ : WithBot ℝ and ⊤ : WithTop ℝ; on a dummy side the region is unbounded and no atom is split; reflection sets of a dummy are empty; reason: ℝ has no ±∞; same utilities
--   - encoding: max / best-u / best-r over (p, q) ∩ Pc → ∀-form bounds (BestUBound: every z ∈ (p, q) ∩ Pc gets at most v); reason: no value is assigned to an empty (p, q) ∩ Pc or an unattained maximum; equivalent wherever the maximum exists
--   - encoding: positions s_{i+2} < ⋯ < s_m ∈ Pc and S′ = {s_{i−1}, s_i, …, s_m} → a Finset T = {s_i, …, s_m} ⊆ Pc with card m − i + 1, min T = s_i and right neighbour s_{i+1}; S′ = T ∪ {s_{i−1}} (botSet); reason: same data; s_{i−1} = −∞ contributes no candidate
--   - reading: cells T(i, s_{i−1}, s_i, s_{i+1}, min-u, max-d) of the table → hypotheses: s_{i−1} = −∞ iff i = 1, s_{i+1} = +∞ iff i = m, positions in Pc, s_{i−1} < s_i < s_{i+1}, min-u, max-d ∈ V; reason: the cells the algorithm fills and reads (PDF 7, 18)
--   - reading: Algorithm 5 line 8: s_{i+2} ranges over Pc → for i = m − 1 the next position s_{i+2} is s_{m+1} = +∞; reason: Algorithm 4 sets T(m, ·) only for s_{m+1} = +∞; with s_{i+2} ∈ Pc every T(m − 1, ·) would stay 0
--   - encoding: best-u over an empty (p, q) ∩ Pc inside the algorithm → 0; reason: utilities are ≥ 0, so the inequalities of C1 against it hold as for an empty maximum
-- source:
--   arXiv:2412.12523v2, Lemma 3, p. 18

import Definitions.hex_fb.hex_cf.Def_HotellingEq_algorithm5

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Lemma 3 (PDF p. 18): for every cell of the table filled by Algorithms 4-5, `T(i, s_{i−1}, s_i, s_{i+1}, min-u, max-d) = 1` iff `min-u ≥ max-d` and there are `s_{i+2} < ⋯ < s_m` in `Pc` such that, for `S′ = {s_{i−1}, …, s_m}`: (a) every `s_j`, `j ≥ i`, is a best response between its neighbours, (b) every such candidate gets at least `min-u`, (c) a new candidate at any `p ∈ Pc \ S′` with `p ≥ s_{i−1}` gets at most `max-d`. `T` is the set `{s_i, …, s_m}`. -/
theorem lemma_3 {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (m i : ℕ) (hi : 1 ≤ i)
    (him : i ≤ m) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ) (hl : l = ⊥ ↔ i = 1)
    (hlP : ∀ a : ℝ, l = (a : WithBot ℝ) → a ∈ PcR Pc) (hs : s ∈ PcR Pc) (hr : r = ⊤ ↔ i = m)
    (hrP : ∀ a : ℝ, r = (a : WithTop ℝ) → a ∈ PcR Pc) (hls : l < (s : WithBot ℝ))
    (hsr : (s : WithTop ℝ) < r) (hmu : mu ∈ Vset V.μ (↑(PcR Pc) : Set ℝ)) (hmd : md ∈ Vset V.μ (↑(PcR Pc) : Set ℝ)) :
    table5 Pc R (massOracle V.μ) m i l s r mu md = true ↔
      (md ≤ mu ∧ ∃ T : Finset ℝ, (↑T : Set ℝ) ⊆ (↑(PcR Pc) : Set ℝ) ∧ T.card = m - i + 1 ∧
        T.min = (s : WithTop ℝ) ∧ rightNbr T s = r ∧
        (∀ t ∈ T, BestUBound V.μ (↑(PcR Pc) : Set ℝ) (leftNbr (T ∪ botSet l) t) (rightNbr (T ∪ botSet l) t)
          (utilSet V.μ (T ∪ botSet l) t)) ∧
        (∀ t ∈ T, mu ≤ utilSet V.μ (T ∪ botSet l) t) ∧
        (∀ z ∈ PcR Pc, l ≤ (z : WithBot ℝ) → z ∉ T ∪ botSet l →
          utilSet V.μ (insert z (T ∪ botSet l)) z ≤ md)) := by sorry

end HotellingEq
