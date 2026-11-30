-- Prove2me | Theorems.hex_29.hex_43.Thm_IDPDilation_theorem_19_reformulation
-- name    : IDPDilation.theorem_19_reformulation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:04:46.75723+00:00
-- url     : https://prove2.me/theorems/2943573c-6c32-51e8-9325-b0dd9cc9e94e
-- title:
--   Splitting large-coefficient rows into indicator rows keeps dual treedepth at most $\ell r+d$ (Ligthart, proof of Theorem 19)
-- statement:
--   Let $K=\{k_1,\dots,k_\ell\}\subseteq\mathbb Z$ be a set of $\ell$ distinct integers, let $B\in K^{r\times n}$, and let $D\in\mathbb Z^{m\times n}$ have dual treedepth at most $d$. Define the indicator matrix $Z\in\{0,1\}^{(\ell r)\times n}$ with rows indexed by $(q,i)\in[\ell]\times[r]$ by
--
--   $$Z_{(q,i),j}=\begin{cases}1&\text{if }B_{ij}=k_q,\\0&\text{otherwise.}\end{cases}$$
--
--   Then:
--
--   1. for every $x\in\mathbb Z^n$ and $i\in[r]$,
--   $$(Bx)_i=\sum_{q\in[\ell]}k_q\,y_{qi},\qquad y_{qi}=(Zx)_{(q,i)}=\sum_{j:\,B_{ij}=k_q}x_j ;$$
--   2. the stacked matrix $\begin{bmatrix}Z\\D\end{bmatrix}$ has dual treedepth at most $\ell r+d$.
--
--   In the proof of Theorem 19 this recasts an integer program with a few rows of arbitrary coefficients from $K$ and a dual-treedepth block $D$ as an instance of the global-variable framework (Lemma 18). The new variables $y$ are the global variables, and the remaining constraint matrix has small coefficients and dual treedepth at most $\ell r+d$.
--
--   **Formalization Note** Dual treedepth is the platform's recursive `IDPDilation.DualTDLe` on all rows, and the stacked matrix is `Matrix.fromRows`. Part 1 is stated as the identity $(Bx)_i=\sum_qk_q\sum_j[B_{ij}=k_q]\,x_j$.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix C, pp. 36–37, proof of Theorem 19: variables y_{qi} = Σ_{j: B_ij = k_q} x_j (eq. (24)), the (ℓr)×n indicator matrix Z, the composite matrix A = [Z; D], the identity b^B_i = Σ_q k_q y_{qi} ⟺ b^B_i = Σ_j B_ij x_j, and 'the constraint matrices … have a dual treedepth of at most ℓr + d'. Cited as [Lig26] in the mission source.

import Mathlib
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth

open Matrix

namespace IDPDilation

theorem theorem_19_reformulation {r m n ℓ : ℕ} (k : Fin ℓ → ℤ) (hk : Function.Injective k)
    (B : Matrix (Fin r) (Fin n) ℤ) (hB : ∀ i j, ∃ q, B i j = k q)
    (D : Matrix (Fin m) (Fin n) ℤ) (d : ℕ) (hD : DualTDLe D d Finset.univ) :
    (∀ (x : Fin n → ℤ) (i : Fin r),
      (B *ᵥ x) i = ∑ q, k q * ∑ j, (if B i j = k q then x j else 0)) ∧
    DualTDLe (Matrix.fromRows (fun (qi : Fin ℓ × Fin r) (j : Fin n) =>
        if B qi.2 j = k qi.1 then (1 : ℤ) else 0) D) (ℓ * r + d) Finset.univ := by sorry

end IDPDilation
