-- Prove2me | Theorems.hex_0b.hex_54.Thm_NestedCollisionTS_lemma_8_9
-- name    : NestedCollisionTS.lemma_8_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:14:45.903522+00:00
-- url     : https://prove2.me/theorems/0b54fe17-3a3a-5933-a6b8-5775f9aa48e5
-- title:
--   Lemma 8.9 — under the predicate and a good structure, success ≤ O(((k+1)T)²((k+1)T+k₀)^{ℓ−1}/(K_sol²N))^{K_sol} (corrected: structure projector; (k+1)T; K ≥ 2)
-- statement:
--   **Lemma 8.9** (arXiv:2602.23763v3, p. 48). Assume $T=\Omega(K)$ and $K\ge2$, and let $k_0$ be arbitrary and $k_1,\dots,k_\ell<K$. Let $K_{sol}$ be the non-negative root of $f(x)=x^\ell+\sum_{i=0}^{\ell-1}k_{\ell-i}x^i-K$. Then
--   $$\frac{\Pr[\{\mathsf{PP},\mathsf{Good},\mathsf{A0}\}\subseteq\mathrm{Str}]}{\Pr[\{\mathsf{PP},\mathsf{Good}\}\subseteq\mathrm{Str}]}+\frac{\Pr[\{\mathsf{PP},\mathsf{Good},\mathsf{A1}\}\subseteq\mathrm{Str}]}{\Pr[\{\mathsf{PP},\mathsf{Good}\}\subseteq\mathrm{Str}]}\le O\Big(\frac{((k+1)T)^2((k+1)T+k_0)^{\ell-1}}{K_{sol}^2N}\Big)^{K_{sol}},$$
--   with $\mathrm{Str}=\mathrm{Expt}_{\mathsf{Structured}}(\Pi^{(k)}_{\mathsf{alter}},K,k_0,\dots,k_\ell)$.
--
--   Lean: $\ell\ge1$ and $c_T>0$ are fixed first, then $C$ and $N_*$, with $T\ge c_TK$. $\mathcal A'$ makes at most $T$ queries and $T$ outputs.
--
--   Differences from the source:
--   - correction: Π_structure = Π_{>k₀} ∏_{i=1}^ℓ Π^{i,*}_{>k_i} (Figure 9) → Π_structure = Π_{≤k₀} ∏_{i=1}^ℓ Π^{i,*}_{≤k_i}; reason: the text after Figure 9 (p. 45) defines GoodStructure as "no i ∈ {0,…,ℓ}, y with more than k_i i-tuples of sum y"; the printed product of the ">" projectors would make a good structure mean that every count is exceeded
--   - correction: the bound's (kT)²(kT + k₀)^{ℓ−1} → ((k+1)T)²((k+1)T + k₀)^{ℓ−1}; reason: the proof (p. 49) counts O((k+1)T) StdDecomp calls (the second-stage run of 𝒜' adds up to T outputs) and Theorem 8.11 (p. 50) uses (ST)² with k = S − 1; the printed bound is 0 at k = 0, where an algorithm outputting two fixed tuples is accepted with probability 1/N (DISPROOF.md); for k ≥ 1 the two forms differ by a factor ≤ 2 inside the O
--   - correction: any threshold K → K ≥ 2; reason: counterexample at K = 1 (DISPROOF.md): k_i = 0, K_sol = 1, an algorithm outputting one fixed tuple t with y_H = H(t) passes the predicate with positive probability and is then accepted with conditional probability 1, while the bound is O(T^{ℓ+1}/N) → 0 for fixed T; the paper applies the lemma with K = 2S^{2ℓ} ≥ 2
--   - encoding: "T = Ω(K)" and the O of the bound → ∀ c_T, ∃ C N_*: T ≥ c_T K; the constant inside the power; reason: standing asymptotic convention of the plan (BRIEF standing assumption 1)
--   - encoding: "K_sol the only real non-negative root" → any real K_sol ≥ 0 with f(K_sol) = 0; reason: the root is unique
--   - encoding: 𝒜' a unitary on XUWARD with PhO queries and Output operations (p. 38) → a list of unitaries on Q × A, PhO queries and Output operations, each reading x, u through a port into Q × A; Gen the Householder reflection mapping |0⟩ to the uniform superposition; reason: format of the registers; every quantity uses Gen only on |0⟩_S and through Gen† followed by Π_reset or a norm
--   - encoding: 2-outcome measurements (Π, I − Π) with Π = Π^{(k)}_alter, which is not a projector (Figures 6-9) → the experiments are sequences of branches ρ ↦ Π ρ Π†, ρ ↦ (I−Π) ρ (I−Π)†; Pr[R ⊆ Expt] is the total trace of the branches recording every result of R; reason: this is how the proofs (pp. 42-43) compute the probabilities
--   - reading: "count how many distinct ℓ-tuples outputted by the prover have sum y" (Figures 7-9) → the number of valid tuples t with r(t) ≠ 0 and H-sum y (H read from the decompressed D); reason: p. 41: 𝒜' outputs t if r(t) is non-zero; distinct tuples read as valid tuples
--   - encoding: ratios of probabilities → real division, with x/0 = 0; reason: a zero denominator forces a zero numerator (the numerator event is contained in the denominator event)
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Lemma 8.9, p. 48

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed
import Definitions.hex_a9.hex_9a.Def_NestedCollisionTS_Advice

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Lemma 8.9** (arXiv:2602.23763v3, p. 48; corrected: `(k+1)T` in place of `kT`, and `K ≥ 2`).
Conditioned on the predicate passing and the structure being good, the success probability of
the last round is bounded if `T = Ω(K)`:
`Pr[{PP, Good, A0} ⊆ Str]/Pr[{PP, Good} ⊆ Str] + Pr[{PP, Good, A1} ⊆ Str]/Pr[{PP, Good} ⊆ Str]
 ≤ O(((k+1)T)²((k+1)T + k₀)^{ℓ-1} / (K_sol² N))^{K_sol}`
for any `k₀` and `k₁, …, k_ℓ < K`, where `K_sol` is the non-negative root of
`f(x) = x^ℓ + ∑_{i=0}^{ℓ-1} k_{ℓ-i} x^i − K` (Figure 9 with predicate `Π^{(k)}_{alter}`).

Corrections. The printed bound has `kT` where the proof (p. 49) counts `O((k+1)T)` `StdDecomp`
calls (the second-stage run of `𝒜'` adds `T` outputs) and Theorem 8.11 (p. 50) uses `ST` with
`k = S − 1`; with `kT` the printed bound is `0` at `k = 0` while an algorithm outputting two fixed
tuples is accepted with probability `1/N`. For `k ≥ 1` the two forms differ by a factor `≤ 2`
inside the `O`. The threshold `K = 1` is excluded: an algorithm outputting one fixed tuple `t`
with `y_H = H(t)` passes the predicate with positive probability and is then accepted with
conditional probability `1`, against a bound `O(T^{ℓ+1}/N)` (DISPROOF.md); the paper uses
`K = 2S^{2ℓ} ≥ 2`.

Reading: `ℓ ≥ 1` and `c_T > 0` fixed first; `C > 0` and `N_*` depend only on them; `N = 2^n ≥ N_*`;
`T ≥ c_T K`; `𝒜'` makes at most `T` queries and `T` `Output` operations; every `k`, `K ≥ 2`, `Q`,
`{y_H}`. Quotients with zero denominator are `0`. -/
theorem lemma_8_9 (l : ℕ) (hl : 1 ≤ l) (cT : ℝ) (hcT : 0 < cT) :
    ∃ C : ℝ, 0 < C ∧ ∃ Nstar : ℕ, ∀ {Q : Type} [Fintype Q] [DecidableEq Q] (n M : ℕ) [NeZero M],
      Nstar ≤ 2 ^ n →
      ∀ (A' : AdvAlg Q M l n) (yH : DStd M n → Fin (2 ^ n)) (k K T : ℕ) (kk : ℕ → ℕ)
        (Ksol : ℝ), A'.Bounded T → 2 ≤ K → cT * K ≤ T → (∀ i ∈ Finset.Icc 1 l, kk i < K) →
        0 ≤ Ksol → fSol l K kk Ksol = 0 →
        exptStructured A' (piAlter A' yH k) K kk [.predicatePassed, .goodStructure, .accept0] /
            exptStructured A' (piAlter A' yH k) K kk [.predicatePassed, .goodStructure] +
          exptStructured A' (piAlter A' yH k) K kk [.predicatePassed, .goodStructure, .accept1] /
            exptStructured A' (piAlter A' yH k) K kk [.predicatePassed, .goodStructure] ≤
          (C * (((k : ℝ) + 1) * T) ^ 2 * (((k : ℝ) + 1) * T + kk 0) ^ (l - 1) / (Ksol ^ 2 * 2 ^ n)) ^ Ksol := by sorry

end NestedCollisionTS
