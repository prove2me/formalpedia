-- Prove2me | Theorems.hex_2e.hex_ec.Thm_AxiomaticProportionality_observation_7_ejr_plus_witness_function
-- name    : AxiomaticProportionality.observation_7_ejr_plus_witness_function
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:52.702293+00:00
-- url     : https://prove2.me/theorems/2eec46a0-361c-5981-bded-f2dd6fce4f05
-- title:
--   Observation 7 — the natural witness function of EJR+ is a witness function
-- statement:
--   EJR+ is witness-based. In particular, its natural witness function $w_{\mathrm{EJR+}}$ is a witness function of EJR+ in the sense of Definition 11.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - encoding: rational thresholds |N′| ≥ ℓn/k, |N′| ≥ |T|n/k, |N′| > ℓn/(k+1) → ℓ·n ≤ k·|N′|, |T|·n ≤ k·|N′|, ℓ·n < (k+1)·|N′| in ℕ; reason: k > 0, so cross-multiplication is an equivalence
--   - encoding: witness function w(I, W) ⊆ 2^N ∖ {∅} for committees W; local embeddings by a bijection Φ_N : N′ → N̂′ and an injection Φ_C on W ∪ ⋃_{N′} A_i → WitnessFn defined on all Finset ℕ with (i), (ii) and ∅ ∉ w(I, W) imposed at committees; Φ_N, Φ_C total maps with Set.BijOn / Set.InjOn / Set.MapsTo on the relevant sets; reason: values at non-committees are never used; every partial map extends to a total one (voter types are non-empty, ℕ is infinite)
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Observation 7, printed p. 14 (PDF p. 15)

import Mathlib
import Definitions.hex_a2.hex_d5.Def_AxiomaticProportionality_NaturalWitnesses

namespace AxiomaticProportionality

/-- **Observation 7** (arXiv:2605.04612v1, printed p. 14, PDF p. 15). EJR+ is a witness-based
proportionality notion; in particular `w_EJR+` is a witness function of EJR+ (Definition 11). -/
theorem observation_7_ejr_plus_witness_function :
    WitnessBased EJRPlus ∧ IsWitnessFunction EJRPlus wEJRPlus := by sorry

end AxiomaticProportionality
