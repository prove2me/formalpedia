-- Prove2me | Theorems.hex_1b.hex_73.Thm_LocalDecodersFT_theorem_4_7
-- name    : LocalDecodersFT.theorem_4_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:47.258469+00:00
-- url     : https://prove2.me/theorems/1b737c9c-077d-575a-aaf6-2c3c3b814cca
-- title:
--   Theorem 4.7 — linear message erosion for the repetition-code decoder
-- statement:
--   For the repetition-code CA decoder on $\mathbb Z$ with any clock period $q\ge2$, there is a constant $b\ge1$ with the following property. Suppose that, in a run from time $t_0$, the syndrome configuration is trivial for all $t\ge t_0$ and $\operatorname{supp}m(t_0)$ lies in a ball of radius $r\ge1$ centred at $x_0$. Then:
--   1. $\operatorname{supp}m(t)=\emptyset$ for all $t\ge t_0+br$;
--   2. $\operatorname{supp}m(t)\subseteq B_{br}(x_0)$ for all $t\ge t_0$.
--
--   This is Definition 3.4 for the repetition-code decoder.
--
--   Differences from the source:
--   - generalization: runs of the decoder → runs started from an arbitrary configuration (errors, corrections, messages) at any time t₀, the clock reading t₀ mod q; reason: covers the runs from the default configuration
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Theorem 4.7, p. 31

import Mathlib
import Definitions.hex_1e.hex_b7.Def_LocalDecodersFT_RepetitionCA

namespace LocalDecodersFT

/-- Theorem 4.7 (linear message erosion; arXiv:2609.11457v2, p. 31). For the repetition-code CA
decoder on `ℤ` with any clock period `q ≥ 2` there is `b ≥ 1` such that: for every time `t₀`,
radius `r ≥ 1`, site `x₀` and every configuration at time `t₀` (arbitrary errors, corrections
and messages; the clock reads `t₀ mod q`), if the syndrome configuration is trivial for all
`t ≥ t₀` and `supp m(t₀) ⊆ B_r(x₀)`, then (1) `supp m(t) = ∅` for all `t ≥ t₀ + b r` and
(2) `supp m(t) ⊆ B_{b r}(x₀)` for all `t ≥ t₀`. -/
theorem theorem_4_7 (q : ℕ) (hq : 2 ≤ q) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ (t0 : ℕ) (r : ℝ), 1 ≤ r → ∀ (x0 : ℤ) (st : RepState),
      (∀ t, t0 ≤ t → ∀ y, (repRunFrom q st t0 t).s y = 0) →
      (∀ y, st.m y = true → (|y - x0| : ℝ) ≤ r) →
      (∀ t : ℕ, (t0 : ℝ) + b * r ≤ t → ∀ y, (repRunFrom q st t0 t).m y = false) ∧
      ∀ t, t0 ≤ t → ∀ y, (repRunFrom q st t0 t).m y = true → (|y - x0| : ℝ) ≤ b * r := by sorry

end LocalDecodersFT
