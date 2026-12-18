-- Prove2me | Theorems.hex_08.hex_6a.Thm_MoriSovereignty_claim_2_thm_4_half_event
-- name    : MoriSovereignty.claim_2_thm_4_half_event
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:52.67394+00:00
-- url     : https://prove2.me/theorems/086a802b-30c5-5a98-b69f-9779227cd8dd
-- title:
--   Claim 2 (proof of Theorem 4) — an event every individual assigns $\tfrac12$ has social probability $\tfrac12$
-- statement:
--   In the setting of the sufficiency proof of Theorem 4 (SEU-rational individuals and society, each $\succsim_i$ satisfying Definition 6, minimal self-interest, restricted sovereignty): if $(z_0, \tfrac12\pi(S)) \in \hat Z$, then $z_0 = \tfrac12$. Here $\tfrac12\pi(S) = (\tfrac12, \dots, \tfrac12)$, so: every event $E$ with $\pi_i(E) = \tfrac12$ for all $i \in I$ has $\pi_0(E) = \tfrac12$.
--
--   Differences from the source:
--   - encoding: I a set of n individuals, X = X_1 × ⋯ × X_n, X_{-i} = ∏_{j≠i} X_j, each X_i with at least two outcomes → a Fintype ι, X = ∀ i, X i, X_{-i} = ∀ j : {j // j ≠ i}, X j, [∀ i, Nontrivial (X i)]; reason: the same products and the standing assumption of p. 5
--   - encoding: countably additive nonatomic probability measure π on Σ → a Mathlib probability Measure with IsNonatomic (every measurable set of positive measure has a measurable subset of strictly smaller positive measure); reason: the standard meaning used by Lyapunov and Dubins–Spanier (pp. 33–34); Mathlib measures are countably additive
--   - encoding: acts F = Σ-measurable maps S → X; preferences ≿ ⊆ F × F; X, X_{-i} with product σ-algebras → ActPref on all maps S → X, compared only on Measurable acts; MeasurableSpace.pi on X and X_{-i}; P^{f,i} = (π_i).map f; reason: the same acts, the same induced distributions
--   - reading: Claim stated inside the sufficiency proof of Theorem 4 → hypotheses of that proof: SEU-rational individuals and society, Definition 6 for each i, minimal self-interest and restricted sovereignty; reason: the claim refers to the proof's objects and assumptions (PDF p. 33)
--   - encoding: Z ⊆ ℝ^n, Ẑ ⊆ ℝ^{n+1} the ranges of π and π̂ = (π_0, π_1, …, π_n) → rangeZ π ⊆ ι → ℝ and rangeZhat π0 π ⊆ ℝ × (ι → ℝ), probabilities as ENNReal.toReal; reason: the same sets; probabilities are finite
-- source:
--   Mori, Individual Sovereignty and Other-Regarding Preferences, arXiv:2606.25904v2, Claim 2 (proof of Theorem 4), p. 33

import Mathlib
import Definitions.hex_67.hex_11.Def_MoriSovereignty_Savage

namespace MoriSovereignty

open MeasureTheory

/-- **Claim 2 (proof of Theorem 4)** (arXiv:2606.25904v2, Claim 2, p. 33). If
`(z_0, ½ π(S)) ∈ Ẑ`, then `z_0 = ½`.

**Formalization Note** `π(S) = (1, …, 1)`, so `½ π(S)` is the constant vector `½`. The claim is
stated with the hypotheses of the sufficiency proof of Theorem 4 it sits in (p. 33): SEU-rational
individuals and society, mutual independence (Definition 6), minimal self-interest and restricted
sovereignty. `Ẑ` is `rangeZhat π_0 π`. -/
theorem claim_2_thm_4_half_event {S : Type*} [MeasurableSpace S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, Nontrivial (X i)]
    (r0 : ActPref S X) (u0 : (∀ j, X j) → ℝ) (π0 : Measure S) (h0 : IsSEU r0 u0 π0)
    (r : ι → ActPref S X) (u : ι → (∀ j, X j) → ℝ) (π : ι → Measure S)
    (hr : ∀ i, IsSEU (r i) (u i) (π i))
    (hMI : ∀ i, MutualIndepActs (r i) (π i) i) (hMSI : MinimalSelfInterest r)
    (hRS : RestrictedSovereign r0 r π) (z0 : ℝ)
    (hz : (z0, fun _ : ι => (1 / 2 : ℝ)) ∈ rangeZhat π0 π) :
    z0 = 1 / 2 := by sorry

end MoriSovereignty
