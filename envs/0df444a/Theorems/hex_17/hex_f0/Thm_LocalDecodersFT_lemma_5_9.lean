-- Prove2me | Theorems.hex_17.hex_f0.Thm_LocalDecodersFT_lemma_5_9
-- name    : LocalDecodersFT.lemma_5_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:46.925782+00:00
-- url     : https://prove2.me/theorems/17f0e2a5-5390-5866-af05-0687bc966a9a
-- title:
--   Lemma 5.9 — linear message erosion for the toric-code decoder
-- statement:
--   For the toric-code CA decoder on $\mathbb Z^2$ with $q=3$, there is a constant $b\ge1$ with the following property. Suppose that, in a run from time $t_0$, the syndrome configuration is trivial for all $t\ge t_0$ and $\operatorname{supp}m(t_0)\subseteq B_r(x)$ for some $r\ge1$. Then:
--   1. $\operatorname{supp}m(t)=\emptyset$ for all $t\ge t_0+br$;
--   2. $\operatorname{supp}m(t)\subseteq B_{br}(x)$ for all $t\ge t_0$.
--
--   Differences from the source:
--   - generalization: runs of the decoder → runs started from an arbitrary configuration at any time t₀, the clock reading t₀ mod 3; reason: covers the runs from the default configuration
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Lemma 5.9, p. 44

import Mathlib
import Definitions.hex_a6.hex_63.Def_LocalDecodersFT_ToricCA

namespace LocalDecodersFT

/-- Lemma 5.9 (linear message erosion; arXiv:2609.11457v2, p. 44). For the toric-code CA decoder
on `ℤ²` with `q = 3` there is `b ≥ 1` such that: for every time `t₀`, radius `r ≥ 1`, site
`x ∈ ℤ²` and every configuration at time `t₀` (arbitrary errors, corrections and messages; the
clock reads `t₀ mod 3`), if the syndrome configuration is trivial for all `t ≥ t₀` and
`supp m(t₀) ⊆ B_r(x)`, then (1) `supp m(t) = ∅` for all `t ≥ t₀ + b r` and
(2) `supp m(t) ⊆ B_{b r}(x)` for all `t ≥ t₀`. -/
theorem lemma_5_9 :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ (t0 : ℕ) (r : ℝ), 1 ≤ r → ∀ (x : Z2) (st : ToricState),
      (∀ t, t0 ≤ t → ∀ y, (toricRunFrom 3 st t0 t).s y = 0) →
      (∀ y, st.anyMsg y → (z2dist y x : ℝ) ≤ r) →
      (∀ t : ℕ, (t0 : ℝ) + b * r ≤ t → ∀ y, ¬ (toricRunFrom 3 st t0 t).anyMsg y) ∧
      ∀ t, t0 ≤ t → ∀ y, (toricRunFrom 3 st t0 t).anyMsg y → (z2dist y x : ℝ) ≤ b * r := by sorry

end LocalDecodersFT
