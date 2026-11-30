-- Prove2me | Theorems.hex_37.hex_46.Thm_IDPDilation_lemma_14_partition
-- name    : IDPDilation.lemma_14_partition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:49:38.526406+00:00
-- url     : https://prove2.me/theorems/374671ea-c038-4c59-b934-1f51bc76fe39
-- title:
--   Lemma 14 of [Lig26]: a split of the multiplicity vector gives a partition of the index set
-- statement:
--   Let $S$ be a finite set of labels, each with an associated column $\mathrm{col}(z)\in\mathbb Z^r$; for example $S=\{-U,\dots,U\}^r$ and $\mathrm{col}(z)=z$, as for the matrix $Z$ in [Lig26]. Let $f:[\ell]\to S$ be a sequence with multiplicity vector $\mu_z=|\{l\in[\ell]: f(l)=z\}|$. Suppose $\mu$ is split as
--
--   $$\mu=\mu^1+\dots+\mu^k,\qquad\mu^j\in\mathbb Z^S_{\ge0}.$$
--
--   Then there is a partition $[\ell]=L_1\sqcup\dots\sqcup L_k$ (given by a map $g:[\ell]\to[k]$, $L_j=g^{-1}(j)$) such that for every $j\in[k]$:
--
--   1. each label $z$ occurs exactly $\mu^j_z$ times in $L_j$: $|\{l\in L_j:f(l)=z\}|=\mu^j_z$;
--   2. $|L_j|=\|\mu^j\|_1$;
--   3. $\displaystyle\sum_{l\in L_j}\mathrm{col}(f(l))=\sum_{z\in S}\mu^j_z\,\mathrm{col}(z)=Z\mu^j$.
--
--   In the proof of Lemma 14 of [Lig26], Lemma 25 splits the multiplicity vector of the rounded error vectors $\lfloor e^l_i\rfloor$ into $k$ pieces with $\|\mu^j\|_1=N'$ and $Z\mu^j=q^j$. This statement turns that split into the index partition $L_1,\dots,L_k$ along which the solution is decomposed.
--
--   **Formalization Note** The hypothesis is stated as $\sum_j\mu^j_z=|\{l:f(l)=z\}|$ for each $z$; the partition is a map `g : Fin ℓ → Fin k`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix B, p. 35, proof of Lemma 14: 'let µ^z_i = |{l ∈ [ℓ] : ⌊e^l_i⌋ = z}| ... Lemma 25 guarantees that there exists a decomposition µ_i = µ^1_i + ··· + µ^k_i for µ^j_i ∈ Z^h_{≥0} satisfying ∥µ^j_i∥_1 = N' and Zµ^j_i = q^j for j ∈ [k]. This decomposition specifies a (not necessarily unique) partition of the index set [ℓ] into k parts L_1, ..., L_k ⊆ [ℓ], each L_j being of cardinality exactly N' and satisfying Σ_{l∈L_j} ⌊e^l_j⌋ = Zµ^j_i = q^j.'

import Mathlib

open Finset

namespace IDPDilation

theorem lemma_14_partition {S : Type} [Fintype S] [DecidableEq S] {ℓ k r : ℕ}
    (col : S → Fin r → ℤ) (f : Fin ℓ → S) (μ : Fin k → S → ℕ)
    (hμ : ∀ z, ∑ j, μ j z = (univ.filter (fun l => f l = z)).card) :
    ∃ g : Fin ℓ → Fin k, ∀ j,
      (∀ z, (univ.filter (fun l => g l = j ∧ f l = z)).card = μ j z) ∧
      (univ.filter (fun l => g l = j)).card = ∑ z, μ j z ∧
      ∑ l ∈ univ.filter (fun l => g l = j), col (f l) = ∑ z, μ j z • col z := by sorry

end IDPDilation
