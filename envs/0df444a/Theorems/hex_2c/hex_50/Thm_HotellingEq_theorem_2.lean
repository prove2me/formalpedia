-- Prove2me | Theorems.hex_2c.hex_50.Thm_HotellingEq_theorem_2
-- name    : HotellingEq.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:16:26.8415+00:00
-- url     : https://prove2.me/theorems/2c50cfb1-7585-58d9-920e-455d43eb4b04
-- title:
--   Theorem 2 — the modified Algorithm 5 decides ϵ-equilibrium existence in polynomial time
-- statement:
--   For finite Pc ⊆ ℤ₊, any voter measure on [0, R] and every ϵ ≥ 0, Algorithm 5 with the modified conditions C1′, C2′ outputs true iff an ϵ-equilibrium (deviations to Pc \ S) of m candidates on Pc exists, and its unit-cost count is polynomial in m and n = |Pc| (uniformly in ϵ).
--
--   Differences from the source:
--   - encoding: voters: a measure F on [0, R]; F(a, b) is the voter mass of the closed interval [a, b] → VoterMeasure R: a finite Borel measure μ on ℝ with μ([0, R]ᶜ) = 0 and R > 0; F(a, b) = μ(Icc a b); reason: Lean convention for a voter distribution on [0, R]; same instances
--   - encoding: Pc ⊆ Z+ a finite set of candidate positions → Pc : Finset ℕ, cast to reals (PcR Pc); reason: Z+ read as the nonnegative integers; same instances
--   - encoding: strategy profile S = (s1, …, sm) of distinct positions, s1 < ⋯ < sm → a Finset ℝ of card m inside Pc (IsProfile); a candidate is identified with her position and s_{i−1}, s_{i+1} are leftNbr S s, rightNbr S s; reason: candidates are interchangeable and positions distinct; the utility depends only on the positions
--   - encoding: m candidates → 1 ≤ m; reason: an instance has at least one candidate; the table is indexed by i ∈ [m]
--   - reading: "polynomial time" (unit-cost real arithmetic, polynomial in m and n = |Pc|) → the explicit program in the Counted model (every arithmetic operation, comparison, oracle query and table read costs 1) with cost ≤ C·(m + |Pc| + 1)^k for universal C, k; reason: the paper's model of computation (PDF 2, 4, 6); poly read as a uniform polynomial bound
--   - reading: Algorithm 5 line 8: s_{i+2} ranges over Pc → for i = m − 1 the next position s_{i+2} is s_{m+1} = +∞; reason: Algorithm 4 sets T(m, ·) only for s_{m+1} = +∞; with s_{i+2} ∈ Pc every T(m − 1, ·) would stay 0
--   - reading: Algorithm 5 as printed has no return line → the program answers the final test of PDF 7: some T(1, −∞, s1, s2, min-u, max-d) = 1; reason: the Section 2 text (PDF 7) and the proof of Theorem 1 (PDF 19) state this test
--   - encoding: best-u over an empty (p, q) ∩ Pc inside the algorithm → 0; reason: utilities are ≥ 0, so the inequalities of C1 against it hold as for an empty maximum
--   - reading: ϵ-equilibrium (PDF 5): deviations s′i ∈ [0, 1] with |s′i − sj| ≥ δ → deviations to Pc \ S (IsEpsEq with δ = 0); reason: in Section 2 Pc is finite; [0, 1] is a leftover of a normalized interval (Definition 1 with slack ϵ)
--   - reading: Appendix A.2 final test: "the instance has an equilibrium" → the ϵ-modified program reports an ϵ-equilibrium; reason: Theorem 2 is about ϵ-equilibrium existence; A.2 and its proof end with the theorem's own notion
--   - reading: Appendix A.1: a cell with min-u < max-d is 0 → in the ϵ-table a cell with min-u < max-d − ϵ is 0 (C1′ checks min-u ≥ max-d − ϵ); reason: C1′ and Lemma 4 replace min-u ≥ max-d by min-u ≥ max-d − ϵ
-- source:
--   arXiv:2412.12523v2, Theorem 2, p. 7

import Definitions.hex_fb.hex_cf.Def_HotellingEq_algorithm5

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Theorem 2 (PDF p. 7): for every `ϵ ≥ 0`, Algorithm 5 with conditions C1′, C2′ decides `ϵ`-equilibrium existence in polynomial time. -/
theorem theorem_2 : ∃ C : ℝ, ∃ k : ℕ, ∀ {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (m : ℕ),
    1 ≤ m → ∀ ε : ℝ, 0 ≤ ε →
      ((algorithm5Eps Pc R (massOracle V.μ) ε m).val = true ↔
        ∃ S : Finset ℝ, IsProfile (↑(PcR Pc) : Set ℝ) m S ∧ IsEpsEq V.μ (↑(PcR Pc) : Set ℝ) 0 ε S) ∧
      ((algorithm5Eps Pc R (massOracle V.μ) ε m).cost : ℝ) ≤ C * ((m : ℝ) + Pc.card + 1) ^ k := by sorry

end HotellingEq
