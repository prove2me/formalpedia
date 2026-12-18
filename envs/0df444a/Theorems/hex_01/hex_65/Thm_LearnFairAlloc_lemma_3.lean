-- Prove2me | Theorems.hex_01.hex_65.Thm_LearnFairAlloc_lemma_3
-- name    : LearnFairAlloc.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:36.660333+00:00
-- url     : https://prove2.me/theorems/0165cbae-3439-5ace-ac58-5a94f71f673d
-- title:
--   Lemma 3 (corrected: the singleton count is that of A′) — a normal form dominating in EF1 probability
-- statement:
--   Let $1\le n<m$, with $n$ agents having identical binary additive valuations on $m$ goods, and let the item values be drawn from $\Gamma$ (i.i.d. Bernoulli$(1/2)$). For every allocation $A$ there is an allocation $A'$ with every $A'_i\neq\emptyset$ and $|\{i : |A'_i|=1\}|=\max(0,2n-m)$, such that $\Pr_{v\sim\Gamma}[A'\text{ is EF1}]\ge\Pr_{v\sim\Gamma}[A\text{ is EF1}]$.
--
--   Differences from the source:
--   - correction: $|\{i \mid |A_i|=1\}|=\max(0,2n-m)$ → $|\{i \mid |A'_i|=1\}|=\max(0,2n-m)$; reason: as printed the clause concerns the given $A$ and fails, e.g. $n=2$, $m=3$, $A=(\{1,2,3\},\emptyset)$ has no singleton bundle while $\max(0,2n-m)=1$; the proof (pp. 24–26, PDF 25–27) constructs $A'$ and reduces "singleton bundles" of the new allocation to $\max(0,2n-m)$, and the proof of Theorem 5 uses the count for the new allocation.
--   - encoding: Section 6.1's standing context (identical binary additive valuations, $\Gamma$, $m>n$, $n$ agents) → explicit hypotheses $0<n<m$, the profile `binVal` and $\Gamma$ as the uniform distribution on `Fin m → Bool`; reason: the lemma is stated inside Section 6.1, and the uniform distribution on $\{0,1\}^m$ is the i.i.d. Bernoulli$(1/2)$ law.
-- source:
--   Liu, Kempe and Micha, arXiv:2606.31457v3, Lemma 3, p. 23 (PDF 24); proof in Section 6.1.1, pp. 24–26 (PDF 25–27)

import Mathlib
import Definitions.hex_ae.hex_14.Def_LearnFairAlloc_Membership

open MeasureTheory

namespace LearnFairAlloc

/-- Lemma 3 (arXiv:2606.31457v3, p. 23, PDF 24; corrected: the singleton count is that of `A′`):
with `n ≥ 1` agents and `m > n` goods under identical binary additive valuations drawn from Γ,
every allocation `A` is weakly dominated in EF1 probability by an allocation `A′` with no empty
bundle and exactly `max(0, 2n − m)` singleton bundles. -/
theorem lemma_3 (n m : ℕ) (hn : 0 < n) (hnm : n < m) (A : Fin n → Finset (Fin m))
    (hA : IsAllocation A) :
    ∃ A' : Fin n → Finset (Fin m), IsAllocation A' ∧ (∀ i, (A' i).Nonempty) ∧
      ((Finset.univ.filter fun i => (A' i).card = 1).card : ℤ) = max 0 (2 * (n : ℤ) - m) ∧
      gammaMeasure m {b | IsEF1 (binVal n m b) A} ≤ gammaMeasure m {b | IsEF1 (binVal n m b) A'} := by sorry

end LearnFairAlloc
