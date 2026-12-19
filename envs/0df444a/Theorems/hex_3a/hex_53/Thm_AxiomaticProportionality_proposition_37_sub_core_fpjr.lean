-- Prove2me | Theorems.hex_3a.hex_53.Thm_AxiomaticProportionality_proposition_37_sub_core_fpjr
-- name    : AxiomaticProportionality.proposition_37_sub_core_fpjr
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:24.604346+00:00
-- url     : https://prove2.me/theorems/3a53148a-ce7f-5718-a97a-f5f3f8e1ebd0
-- title:
--   Proposition 37 — sub-core committees satisfy FPJR
-- statement:
--   Every committee in the sub-core satisfies FPJR.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - encoding: rational thresholds |N′| ≥ ℓn/k, |N′| ≥ |T|n/k, |N′| > ℓn/(k+1) → ℓ·n ≤ k·|N′|, |T|·n ≤ k·|N′|, ℓ·n < (k+1)·|N′| in ℕ; reason: k > 0, so cross-multiplication is an equivalence
--   - reading: A_i ∩ C′ ⊃ A_i ∩ W (Definition 30) → strict superset ⊂; reason: the brief and the proof of Proposition 36 use a proper superset; with ⊇ the whole electorate (k-large) would deviate with C′ = ⋃_i (A_i ∩ W) ⊆ W of size at most k, so no committee would be in the sub-core
--   - reading: deviating groups N′ of the core, FJR and FPJR (no non-emptiness stated) → N′ non-empty; reason: the empty group is (β, ∅)-cohesive (and deviates with T = ∅ for the core), which would make every committee violate the notion; the cited sources and all of the paper's arguments use non-empty groups
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Proposition 37, printed p. 42 (PDF p. 43)

import Mathlib
import Definitions.hex_ca.hex_19.Def_AxiomaticProportionality_FullNotions

namespace AxiomaticProportionality

/-- **Proposition 37** (arXiv:2605.04612v1, printed p. 42, PDF p. 43). Every committee in the
sub-core satisfies FPJR (`sub-core ⊆ FPJR`). -/
theorem proposition_37_sub_core_fpjr : Refines SubCore FPJR := by sorry

end AxiomaticProportionality
