-- Prove2me | Theorems.hex_24.hex_f7.Thm_IDPDilation_theorem_2_block_bounds
-- name    : IDPDilation.theorem_2_block_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:44:54.250129+00:00
-- url     : https://prove2.me/theorems/24f73e15-388e-4484-b90d-9b36f35c46a8
-- title:
--   Theorem 2 of [Lig26]: $\|\mathrm{diag}(D_1,\dots,D_n)\|_\infty\le s\Delta$ and at most $nts$ nonzeros
-- statement:
--   Let $D_1,\dots,D_n\in\mathbb Z^{t\times s}$ have all entries bounded by $\Delta$ in absolute value, and let
--
--   $$A=\begin{pmatrix}D_1&&\\&\ddots&\\&&D_n\end{pmatrix}\in\mathbb Z^{tn\times sn}$$
--
--   be the block-diagonal second-stage matrix of a two-stage stochastic integer program. Then:
--
--   1. every row of $A$ has absolute row sum at most $s\Delta$, i.e. $\|A\|_\infty\le s\Delta=:U$;
--   2. $A$ has at most $n\,t\,s$ nonzero entries, so a product $Ax$ can be computed with $T_{\mathrm{mul}}=O(nst)$ operations.
--
--   These are the two parameters $U$ and $T_{\mathrm{mul}}$ fed into the framework (Lemma 18) in the proof of Theorem 2 of [Lig26].
--
--   **Formalization Note** $A$ is Mathlib's `Matrix.blockDiagonal D`, indexed by `Fin t × Fin n` (rows) and `Fin s × Fin n` (columns).
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, p. 22, proof of Theorem 2 (two-stage stochastic IPs): 'We apply Lemma 18 to the constraint matrices C ∈ Z^{tn×r} and A ∈ Z^{tn×sn} given by ... A = diag(D_1, ..., D_n) ... We can compute a product Ax in time T_mul = O(nst) and can estimate ∥A∥∞ ≤ s∆ =: U.'

import Mathlib

namespace IDPDilation

theorem theorem_2_block_bounds {n t s : ℕ} (Δ : ℤ) (D : Fin n → Matrix (Fin t) (Fin s) ℤ)
    (hD : ∀ k i j, |D k i j| ≤ Δ) :
    (∀ r, ∑ c, |Matrix.blockDiagonal D r c| ≤ (s : ℤ) * Δ) ∧
    (Finset.univ.filter (fun rc : (Fin t × Fin n) × (Fin s × Fin n) =>
        Matrix.blockDiagonal D rc.1 rc.2 ≠ 0)).card ≤ n * t * s := by sorry

end IDPDilation
