-- Prove2me | Theorems.hex_41.hex_56.Thm_SchmidtNonAdd_lemma_1
-- name    : SchmidtNonAdd.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:09.708988+00:00
-- url     : https://prove2.me/theorems/41565862-518c-5939-b8f2-05cc6564a70f
-- title:
--   Lemma 1 (corrected: $d=1$ or $d$ prime; fails for composite $d$) — nonzero combinations of the $|\phi_k\rangle$ have coherence rank $\ge d+1$
-- statement:
--   Let $d\ge1$ and $|\phi_k\rangle=\frac1{\sqrt{d+1}}\big(|k\rangle+\sum_{j<d}e^{-2\pi i jk/d}|d+j\rangle\big)\in\mathbb C^{2d}$ for $k<d$.
--
--   (a) If $d=1$ or $d$ is prime, then for every nonzero $a\in\mathbb C^d$ the vector $|\kappa\rangle=\sum_{k<d}a_k|\phi_k\rangle$ has coherence rank $r_c(\kappa)\ge d+1$.
--
--   (b) If $d$ is composite, there is a nonzero $a\in\mathbb C^d$ with $r_c\big(\sum_k a_k|\phi_k\rangle\big)\le d$.
--
--   The source states (a) for every $d$ and every linear combination; (b) shows that this is false for composite $d$.
--
--   Differences from the source:
--   - correction: 'Any linear combination |κ⟩ = Σ_k a_k|ϕ_k⟩ has coherence rank at least d + 1', for every d → (a) for d = 1 or d prime and a ≠ 0; (b) for composite d some a ≠ 0 gives rank ≤ d; reason: a = 0 gives κ = 0 (rank 0); r_c(κ) = |supp a| + |supp DFT_d(a)|, and for d = pq the indicator of the subgroup qℤ_d gives p + q ≤ d (d = 4, a = (1,0,1,0): κ has 4 nonzero coordinates, not ≥ 5); the proof's step 'v cannot have more than t − 1 vanishing elements' needs all minors of the Fourier matrix nonzero, which is Chebotarev's theorem for prime d and fails for composite d
--   - encoding: d ∈ ℕ (Eq. (28): 'each non-negative integer d') → 1 ≤ d; reason: for d = 0 there are no vectors ϕ_k and ℂ^{2d} = ℂ^0 carries no state
--   - encoding: ℂ^{2d} with basis |0⟩,…,|d−1⟩,|d⟩,…,|2d−1⟩ → index type Fin d ⊕ Fin d (Sum.inl i ↔ |i⟩, Sum.inr j ↔ |d + j⟩); reason: a relabeling of the incoherent basis; coherence rank and DIO are unchanged
-- source:
--   Q. Yue and E. Chitambar, The Zero-error Entanglement Cost is Highly Non-Additive, arXiv:1808.10516v1, Lemma 1, p. 5 (PDF p. 5)

import Mathlib
import Definitions.hex_a3.hex_ad.Def_SchmidtNonAdd_Coherence

open Filter Topology
open scoped Matrix ComplexOrder

noncomputable section

namespace SchmidtNonAdd

/-- arXiv:1808.10516v1, Lemma 1 (p. 5), corrected: let `d ≥ 1`. (a) If `d = 1` or `d` is prime,
every nonzero combination `κ = Σ_k a_k ϕ_k ∈ ℂ^{2d}` has coherence rank at least `d + 1`.
(b) If `d` is composite, some nonzero combination has coherence rank at most `d`. -/
theorem lemma_1 (d : ℕ) (hd : 1 ≤ d) :
    ((d = 1 ∨ d.Prime) →
        ∀ a : Fin d → ℂ, a ≠ 0 → d + 1 ≤ coherenceRankVec (∑ k, a k • phiK d k)) ∧
      (¬ (d = 1 ∨ d.Prime) →
        ∃ a : Fin d → ℂ, a ≠ 0 ∧ coherenceRankVec (∑ k, a k • phiK d k) ≤ d) := by sorry

end SchmidtNonAdd
