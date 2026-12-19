-- Prove2me | Theorems.hex_41.hex_7f.Thm_HotellingEq_proposition_2
-- name    : HotellingEq.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:20.92471+00:00
-- url     : https://prove2.me/theorems/417fda25-7d62-53cd-a0ce-a8a39d50c177
-- title:
--   Proposition 2 — at most C(n+2, 3) = O(n³) utility values
-- statement:
--   For finite Pc ⊆ ℤ₊ with n = |Pc| and any voter measure, the set V of utilities a candidate can obtain in some profile is finite, has at most C(n+2, 3) elements, and C(n+2, 3) = O(n³).
--
--   Differences from the source:
--   - encoding: voters: a measure F on [0, R]; F(a, b) is the voter mass of the closed interval [a, b] → VoterMeasure R: a finite Borel measure μ on ℝ with μ([0, R]ᶜ) = 0 and R > 0; F(a, b) = μ(Icc a b); reason: Lean convention for a voter distribution on [0, R]; same instances
--   - encoding: Pc ⊆ Z+ a finite set of candidate positions → Pc : Finset ℕ, cast to reals (PcR Pc); reason: Z+ read as the nonnegative integers; same instances
--   - reading: V = {u(s, S) | S a strategy profile, s ∈ S} with |S| relaxed (PDF 5) → V over all finite S ⊆ Pc; reason: PDF 5 relaxes |S| = m for Section 2; the bound for this larger set covers the profiles with |S| = m
--   - encoding: |V| ≤ C(n+2, 3) = O(n³) → V finite, ncard V ≤ C(n+2, 3), and ∃ C, ∀ n ≥ 1, C(n+2, 3) ≤ C·n³; reason: ncard of an infinite set would be 0, so finiteness is stated; O(·) with a universal constant
-- source:
--   arXiv:2412.12523v2, Proposition 2, p. 6

import Definitions.hex_de.hex_34.Def_HotellingEq_utilTriple

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Proposition 2 (PDF p. 6): the set `V` of utility values is finite, `|V| ≤ C(n+2, 3)` with `n = |Pc|`, and `C(n+2, 3) = O(n³)`. -/
theorem proposition_2 {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) :
    (Vset V.μ (↑(PcR Pc) : Set ℝ)).Finite ∧ (Vset V.μ (↑(PcR Pc) : Set ℝ)).ncard ≤ Nat.choose (Pc.card + 2) 3 ∧
      ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → Nat.choose (n + 2) 3 ≤ C * n ^ 3 := by sorry

end HotellingEq
