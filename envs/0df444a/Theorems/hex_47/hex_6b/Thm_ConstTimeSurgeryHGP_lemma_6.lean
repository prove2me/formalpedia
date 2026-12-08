-- Prove2me | Theorems.hex_47.hex_6b.Thm_ConstTimeSurgeryHGP_lemma_6
-- name    : ConstTimeSurgeryHGP.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:10:04.400488+00:00
-- url     : https://prove2.me/theorems/476baa2f-8fe3-592a-8812-9a47e00a2acb
-- title:
--   Lemma 6: $\ker(I_M\otimes\partial_C)=\operatorname{span}\{b_m\otimes c\}$ for $\ker\partial_C=\operatorname{span}\{c\}$, $c\ne0$
-- statement:
--   Let $\partial_C:\mathbb F_2^{n}\to\mathbb F_2^{m}$ be a parity-check matrix whose kernel is spanned by a single nonzero vector $c$, i.e. $\ker\partial_C=\operatorname{span}\{c\}$ and $c\ne0$. Let $\{b_1,\dots,b_M\}$ be a basis of $\mathbb F_2^M$ and $\partial'_C=I_M\otimes\partial_C$. Then
--
--   $$
--   \ker(\partial'_C)=\operatorname{span}\{b_m\otimes c: m\in[M]\},
--   $$
--
--   and the vectors $b_m\otimes c$ are linearly independent, so they form a basis of $\ker\partial'_C$.
--
--   For $M$ copies of a cyclic repetition code ($c=\mathbf 1_d$) this lets the logical operators of $M$ toric codes be written in any basis of $\mathbb F_2^M$, in particular one that contains the measured vector $b$.
--
--   **Formalization Note** $b_m\otimes c$ is the vector $(j,k)\mapsto b_m(j)\,c(k)$ on $[M]\times[n]$; $I_M\otimes\partial_C$ is the Kronecker product.
--
--   Differences from the source:
--   - reading: hypothesis "$c\in\ker(\partial_C)$" → $\ker\partial_C=\operatorname{span}\{c\}$ and $c\ne0$; reason: in Appendix B $c$ is the fixed all-ones word $\mathbf 1_d$ of (B3), p. 25, and $\partial_C$ the cyclic repetition check matrix, whose kernel is $\operatorname{span}\{\mathbf 1_d\}$; the proof uses exactly this ("Since $\{c\}$ is the basis for $\ker(\partial_C)$", p. 26). Read without that context (e.g. $c=0$) the sentence would be false; no case of the paper's setting is excluded.
--   - generalization: $\partial_C$ the $d\times d$ cyclic repetition check matrix → any $m\times n$ matrix with one-dimensional kernel; reason: the proof uses only $\ker\partial_C=\operatorname{span}\{c\}$; the cyclic repetition matrix is an instance.
--   - reading: the conclusion adds that $\{b_m\otimes c\}$ is linearly independent; reason: the proof's last sentence states "$\{b_m\otimes c\}$ is spanning and linearly independent".
-- source:
--   Chang, He, Yoder, Zhu, Jochym-O'Connor, arXiv:2603.02157v1, Lemma 6, p. 26 (proof eqs. (B9)-(B11)); setting eqs. (B5), (B8)

import Mathlib

open scoped Kronecker

namespace ConstTimeSurgeryHGP

/-- Lemma 6 (arXiv:2603.02157v1, p. 26; `c` the all-ones word of (B3)): if `ker ∂_C = span{c}` with `c ≠ 0` and
`{b_m}` is a basis of `𝔽₂^M`, then `ker(I_M ⊗ ∂_C) = span{b_m ⊗ c}` and the vectors
`b_m ⊗ c` are linearly independent. -/
theorem lemma_6 {M m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (c : Fin n → ZMod 2)
    (hc0 : c ≠ 0) (hker : LinearMap.ker H.mulVecLin = Submodule.span (ZMod 2) {c})
    (b : Module.Basis (Fin M) (ZMod 2) (Fin M → ZMod 2)) :
    LinearMap.ker ((1 : Matrix (Fin M) (Fin M) (ZMod 2)) ⊗ₖ H).mulVecLin =
        Submodule.span (ZMod 2) (Set.range fun j => fun p : Fin M × Fin n => b j p.1 * c p.2) ∧
      LinearIndependent (ZMod 2) (fun j => fun p : Fin M × Fin n => b j p.1 * c p.2) := by sorry

end ConstTimeSurgeryHGP
