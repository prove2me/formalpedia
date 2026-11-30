-- Prove2me | Theorems.hex_37.hex_71.Thm_SwitchingRegret_Dyadic_epochLaw_le_of_assemble
-- name    : SwitchingRegret.Dyadic.epochLaw_le_of_assemble
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:05:38.698692+00:00
-- url     : https://prove2.me/theorems/37716196-037b-479f-aeaf-29fb5e9632d6
-- title:
--   Conditioning an epoch seed on routing, main and rate coordinates
-- statement:
--   Let $E$ be a measurable set of epoch seeds that depends on the routing coordinates only through their position relative to $1/2$ (changing routing coordinates without crossing $1/2$, and keeping all other coordinates, does not change membership in $E$). Suppose that for every valid choice $f$ of routing bits, main-branch seeds and interval-rate seeds (the latter two in $(0,1)$), the set of challenge seeds $v$ for which the assembled seed lies in $E$ has probability at most $\delta$ under the uniform product law. Then $E$ itself has probability at most $\delta$ under the law of an epoch seed.
--
--   This is the tower-property step "a bound conditional on $\mathcal F^{\rm rate}_j$ implies the same unconditional bound".
-- source:
--   Mengxiao Zhang, Toward Optimal Switching Regret for Multi-Armed Bandits with Oblivious Adversary, STOC 2027 submission #99, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/99.pdf, Appendix A.1 ($\mathcal F^{\rm rate}_j$ and the challenge seeds), used in the proofs of Lemmas 4.5 and A.2

import Definitions.hex_16.hex_56.Def_SwitchingRegret_Dyadic_Continuation

open MeasureTheory

namespace SwitchingRegret.Dyadic

theorem epochLaw_le_of_assemble {T : ℕ} (E : Set (EpochSeed T)) (hE : MeasurableSet E)
    (hinv : ∀ xi xi' : EpochSeed T, (∀ k, (xi (.inl k) < 1 / 2 ↔ xi' (.inl k) < 1 / 2)) →
      (∀ k, xi (.inr k) = xi' (.inr k)) → (xi ∈ E ↔ xi' ∈ E))
    (δ : ENNReal) (h : ∀ f : FixedSeeds T, f.valid → challengeLaw T {v | assemble f v ∈ E} ≤ δ) :
    epochLaw T E ≤ δ := by sorry

end SwitchingRegret.Dyadic
