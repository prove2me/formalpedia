-- Prove2me | Theorems.hex_0e.hex_72.Thm_HotellingEq_lemma_10
-- name    : HotellingEq.lemma_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:41.834171+00:00
-- url     : https://prove2.me/theorems/0e72ff95-80f5-5b66-93a6-928478418452
-- title:
--   Lemma 10 — a start cell with value 1 exists iff an equilibrium exists
-- statement:
--   For the D.2.1 table (finite Pc ⊆ ℤ₊, oracle for F, m ≥ 1): some start cell η′ = (m − λ₁ − λ₂ − λ₃, −∞, −∞, s₁, s₂, s₃, 0, 0, λ₁, λ₂, λ₃, min-u, max-d) with s₁ ∈ Pc, s₂, s₃ ∈ Pc ∪ {+∞} has T(η′) = 1 iff an equilibrium Ψ of m candidates on Pc exists.
--
--   Differences from the source:
--   - encoding: voters: a measure F on [0, R]; F(a, b) is the voter mass of the closed interval [a, b] → VoterMeasure R: a finite Borel measure μ on ℝ with μ([0, R]ᶜ) = 0 and R > 0; F(a, b) = μ(Icc a b); reason: Lean convention for a voter distribution on [0, R]; same instances
--   - encoding: Pc ⊆ Z+ a finite set of candidate positions → Pc : Finset ℕ, cast to reals (PcR Pc); reason: Z+ read as the nonnegative integers; same instances
--   - encoding: Ψ = (S, λ): sorted distinct locations with multiplicities λi > 0, Σλi = m; Ψ + s, Ψ − s → a finitely supported c : ℝ →₀ ℕ (support S, c(si) = λi); Ψ + s = c + single s 1, Ψ − s = c − single s 1; reason: exactly the two cases of each definition on PDF 31
--   - encoding: dummy candidates s0 = −∞, s_{m+1} = +∞ (B(±∞, Pv) = B2(±∞, Pv) = ∅) → ⊥ : WithBot ℝ and ⊤ : WithTop ℝ; on a dummy side the region is unbounded and no atom is split; reflection sets of a dummy are empty; reason: ℝ has no ±∞; same utilities
--   - encoding: m candidates → 1 ≤ m; reason: an instance has at least one candidate; the table is indexed by i ∈ [m]
--   - reading: η′ with ∆ = m − λ₁ − λ₂ − λ₃ → only λ₁ + λ₂ + λ₃ ≤ m; reason: a cell with a negative ∆ is 0 (PDF 33); ℕ subtraction would otherwise truncate
--   - reading: "for some values s1, s2, s3, λ1, λ2, λ3, min-u, max-d" → s₁ ∈ Pc, s₂, s₃ ∈ Pc ∪ {+∞}, multiplicities natural numbers, min-u, max-d real; reason: the table iterates over locations in Pc ∪ {±∞}
-- source:
--   arXiv:2412.12523v2, Lemma 10, p. 33

import Definitions.hex_b7.hex_e6.Def_HotellingEq_multiTable

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Lemma 10 (PDF p. 33): `T(η′) = 1` for some start cell `η′ = (m − λ₁ − λ₂ − λ₃, −∞, −∞, s₁, s₂, s₃, 0, 0, λ₁, λ₂, λ₃, min-u, max-d)` iff an equilibrium exists. -/
theorem lemma_10 {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (m : ℕ) (hm : 1 ≤ m) :
    (∃ (s1 : ℝ) (s2 s3 : WithTop ℝ) (l1 l2 l3 : ℕ) (mu md : ℝ), s1 ∈ PcR Pc ∧
        (∀ a : ℝ, s2 = (a : WithTop ℝ) → a ∈ PcR Pc) ∧ (∀ a : ℝ, s3 = (a : WithTop ℝ) → a ∈ PcR Pc) ∧
        l1 + l2 + l3 ≤ m ∧
        multiTable Pc R (massOracle V.μ) m (m - (l1 + l2 + l3)) (startKey s1 s2 s3 l1 l2 l3 mu md) = true) ↔
      ∃ c : ℝ →₀ ℕ, IsMProfile (↑(PcR Pc) : Set ℝ) m c ∧ IsMPNE V.μ (↑(PcR Pc) : Set ℝ) c := by sorry

end HotellingEq
