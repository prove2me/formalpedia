-- Prove2me | Theorems.hex_09.hex_18.Thm_IDPDilation_theorem_3_norm_bound_sharp
-- name    : IDPDilation.theorem_3_norm_bound_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:40:34.756021+00:00
-- url     : https://prove2.me/theorems/09188315-c931-5daf-be5c-f1ca3626a35c
-- title:
--   The estimate $\|A\|_\infty\le n+s\Delta$ for the $n$-fold matrix (19) can fail; the true value is $\max(n,t\Delta)$
-- statement:
--   There are $n,s,t,\Delta$, blocks $D_1,\dots,D_n\in\{-\Delta,\dots,\Delta\}^{s\times t}$, and the corresponding $n$-fold matrix
--
--   $$A=\begin{pmatrix} I_t & \cdots & I_t\\ D_1 & & \\ & \ddots & \\ & & D_n\end{pmatrix}$$
--
--   of [Lig26, (19)] such that some row of $A$ has absolute row sum strictly larger than $n+s\Delta$, and some row has absolute row sum exactly $\max(n,t\Delta)$. Concretely, $n=s=\Delta=1$, $t=3$ and $D_1=(1\ 1\ 1)$ give the row $(1,1,1)$ with absolute sum
--
--   $$3>2=n+s\Delta .$$
--
--   Thus the estimate $\|A\|_\infty\le n+s\Delta$ in the proof of Theorem 3 of [Lig26] should read $\|A\|_\infty\le\max(n,t\Delta)\le n+t\Delta$; see `IDPDilation.theorem_3_nfold_bounds`. Since $U$ enters the running time only through $\log((1+2U)\|u-l\|_\infty)$, the final bound of Theorem 3 is unaffected.
--
--   **Formalization Note** The matrix is specified entrywise, with rows indexed by $[t]\sqcup([n]\times[s])$ and columns by $[n]\times[t]$.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Section 3, p. 24, proof of Theorem 3: 'With respect to the remaining conditions in Lemma 18, we can estimate ‖A‖∞ ≤ n + s∆ =: U' for the matrix (19) A = [I ⋯ I; D1; ⋱; Dn]; ‖A‖∞ is the induced matrix norm of Lemma 18 (maximum absolute row sum, as used on p. 21: ‖s − (b̂ − Al)‖∞ ≤ ‖A‖∞‖u − l‖∞).

import Mathlib

namespace IDPDilation

theorem theorem_3_norm_bound_sharp :
    ∃ (n s t Δ : ℕ) (D : Fin n → Matrix (Fin s) (Fin t) ℤ)
      (A : Matrix (Fin t ⊕ (Fin n × Fin s)) (Fin n × Fin t) ℤ),
      (∀ i a b, |D i a b| ≤ Δ) ∧
      (∀ k i k', A (Sum.inl k) (i, k') = if k = k' then 1 else 0) ∧
      (∀ i a i' b, A (Sum.inr (i, a)) (i', b) = if i = i' then D i a b else 0) ∧
      (∃ row, (n + s * Δ : ℤ) < ∑ c, |A row c|) ∧
      (∃ row, ∑ c, |A row c| = (max n (t * Δ) : ℤ)) := by sorry

end IDPDilation
