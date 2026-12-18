-- Prove2me | Theorems.hex_12.hex_20.Thm_AdvFTQC_LargeAlphabet_lemma_6_7
-- name    : AdvFTQC.LargeAlphabet.lemma_6_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T09:03:06.023605+00:00
-- url     : https://prove2.me/theorems/12206ba9-2868-5bfb-a3c7-ef259515920c
-- title:
--   Lemma 6.7 — existence of a code family suitable for fault tolerance with $d_i=(n/8)^i$
-- statement:
--   For every $u,n,k\in\mathbb N$ with $n\ge8$, $k\le n/8$ and every $q=q_0^{\prod_{i\in[u]}n'_i}$ with $q_0\ge n$ a prime power and each $n'_i\ge n$ an integer, there exists a family $\mathcal C^*$ that is suitable for fault-tolerance (Definition 6.5) with parameters $(q,u,n,k,d=(d_1,\dots,d_u))$ for $d_i=(n/8)^i$.
--
--   **Formalization Note** $\mathbb F_q$ is a finite field `F` with `Fintype.card F = q₀ ^ ∏ i, n' i`; $k\le n/8$ is `8 * k ≤ n`. The family is `𝒞 : Fin u → Set (EncodedCode F (Fin n) (Fin k) Empty)` and suitability is `IsSuitableFT 𝒞 (dPar n)`.
--
--   Differences from the source:
--   - encoding: d = (d_1, …, d_u) ∈ ℕ^u with d_i = (n/8)^i → the real sequence dPar n i = (n/8)^i, distances compared in [0, ∞]; reason: (n/8)^i need not be an integer; integer distances are compared with the same real numbers
--   - reading: Definition 6.5, Item 2: for every I ⊆ [u] → for every nonempty I ⊆ [u]; reason: d_0 is not among the parameters (d_1, …, d_u); for I = ∅ the product is the one-qudit code of distance 1 = (n/8)^0 in any case
--   - encoding: a family C^i of pairs (C^i, Enc_{C^i}) of [[n, k]]_q CSS non-subsystem codes with CSS encoding maps → a set of EncodedCode F (Fin n) (Fin k) Empty, whose members are required to be non-subsystem with CSS encoding maps (IsSuitableFT.members); reason: Lean representation of Definition 6.5's families
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 6.7, p. 67

import Mathlib
import Definitions.hex_bf.hex_00.Def_AdvFTQC_LargeAlphabet_SuitableFamily

open scoped BigOperators Matrix ENNReal

namespace AdvFTQC.LargeAlphabet

/-- **Lemma 6.7** (arXiv:2608.16857v2, p. 67). For every `u, n, k ∈ ℕ` with `n ≥ 8`, `k ≤ n/8` and
every `q = q₀^{∏_{i ∈ [u]} n'_i}` with `q₀ ≥ n` a prime power and each `n'_i ≥ n` an integer (`F` a
finite field with `q` elements), there exist families `C^i`, `i ∈ [u]`, of `[[n, k]]_q` CSS
non-subsystem codes with CSS encoding maps such that `C^* = ⊔_{I ⊆ [u]} C^I` is suitable for fault
tolerance (Definition 6.5) with parameters `(q, u, n, k, d = (d_1, …, d_u))` for `d_i = (n/8)^i`. -/
theorem lemma_6_7 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (u n k : ℕ) (hn : 8 ≤ n) (hk : 8 * k ≤ n)
    (q₀ : ℕ) (hq₀ : IsPrimePow q₀) (hq₀n : n ≤ q₀)
    (n' : Fin u → ℕ) (hn' : ∀ i, n ≤ n' i) (hq : Fintype.card F = q₀ ^ ∏ i, n' i) :
    ∃ 𝒞 : Fin u → Set (EncodedCode F (Fin n) (Fin k) Empty), IsSuitableFT 𝒞 (dPar n) := by sorry

end AdvFTQC.LargeAlphabet
