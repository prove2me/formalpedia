-- Prove2me | Theorems.hex_3a.hex_5a.Thm_LeeYangTensors_lemma_1
-- name    : LeeYangTensors.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:49.719623+00:00
-- url     : https://prove2.me/theorems/3a5a29ba-0c6b-5e7a-9771-c751ac8b65c0
-- title:
--   Lemma 1: contracting two indices preserves the Lee-Yang radii
-- statement:
--   Let $n\ge2$, let $\mathbf r\in\mathbb R^n_+$ and $\psi\in LY_n(\mathbf r)$. Let $\phi\in(\mathbb C^2)^{\otimes(n-2)}$ be obtained from $\psi$ by contracting a pair of indices $i<j$,
--
--   $$
--   \phi_{x'}=\sum_{a\in\{0,1\}}\psi_{x'\text{ with }a\text{ inserted at positions }i\text{ and }j},
--   $$
--
--   and let $\mathbf r'$ be $\mathbf r$ with the components $r_i$ and $r_j$ deleted. Then:
--
--   1. if $r_ir_j>1$, then $\phi\in LY_{n-2}(\mathbf r')$;
--   2. if $r_ir_j=1$, then $\phi$ is identically zero or $\phi\in LY_{n-2}(\mathbf r')$.
--
--   Tensor products, matrix products, traces and partial traces are iterated contractions, so this lemma is the engine behind every closure property of Lee-Yang tensors in the paper.
--
--   Differences from the source:
--   - encoding: tensor with n ≥ 2 indices, pair i < j of positions → tensor with m + 2 indices, i : Fin (m+1), j : Fin (m+2) with i.val < j.val; r_i is r (Fin.castSucc i); reason: Lean index types; every pair i < j of the paper is represented exactly once
-- source:
--   Wong, Bravyi, Gosset, Liu, Lee-Yang tensors and Hamiltonian complexity, arXiv:2602.03605v1, Lemma 1 (Tensor contraction), p. 4; proof in Appendix A, pp. 31-32

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic

namespace LeeYangTensors

theorem lemma_1 {m : ℕ} (r : Fin (m + 2) → ℝ) (ψ : Tensor (m + 2)) (hψ : IsLYn r ψ)
    (i : Fin (m + 1)) (j : Fin (m + 2)) (hij : i.val < j.val) :
    (1 < r (Fin.castSucc i) * r j →
        IsLYn (fun k => r (j.succAbove (i.succAbove k))) (contract ψ i j)) ∧
      (r (Fin.castSucc i) * r j = 1 →
        contract ψ i j = 0 ∨ IsLYn (fun k => r (j.succAbove (i.succAbove k))) (contract ψ i j)) := by sorry

end LeeYangTensors
