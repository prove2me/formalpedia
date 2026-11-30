-- Prove2me | Theorems.hex_18.hex_1f.Thm_ExplicitTensorBarrier694_Explicit_L34_block_rank
-- name    : ExplicitTensorBarrier694.Explicit.L34.block_rank
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:13:33.256176+00:00
-- url     : https://prove2.me/theorems/181f8f4c-2174-54a3-8864-ce8d1cbed48b
-- title:
--   Block upper triangular Koszul submatrix of a restriction of $T_{e,m}$ (proof of Lemma 3.4)
-- statement:
--   Let $e\ge2$, $s=2e-1$, $0\le i<m$, and let $T_{e,m}$ be the tensor of equation (3.2). Let $\varphi_1,\dots,\varphi_s\in F_i=\bigoplus_{i'\le i}A_{i'}^*$ be arbitrary covectors, let $S\in\mathbb C^s\otimes B\otimes C$ be the restriction with entries
--
--   $$S_{\ell,b,c}=\sum_{a}\varphi_\ell(a)\,(T_{e,m})_{a,b,c},$$
--
--   and let $f_\ell(t)=\sum_{\alpha<e^2}\varphi_\ell(a_{i,\alpha})t^\alpha$. Then, with $M_f(t)=K_{e-1}(Q_f(t))$ as in Definition 3.2,
--
--   $$\operatorname{rank}K_{e-1}(S)\ \ge\ \sum_{j=0}^{me-i-1}\operatorname{rank}M_f(2^j).$$
--
--   Indeed, retaining in $K_{e-1}(S)$ the column blocks $\Lambda^{e-1}E\otimes B_j^*$ and the row blocks $\Lambda^eE\otimes C_{j+i}$ for $0\le j<me-i$ gives a block upper triangular matrix, because $T_{e,m}$ is supported on $k=i'+j$ and $\varphi_\ell$ vanishes on the blocks $i'>i$; its diagonal block indexed by $j$ is exactly $M_f(2^j)$. The rank of a block upper triangular matrix is at least the sum of the ranks of its diagonal blocks. This is the second step of the proof of Lemma 3.4.
--
--   **Formalization Note** The polynomials $f_\ell$ are not assumed monic here; Koszul matrices use increasing subsets as exterior basis indices, and $M_f(t)$ is `polynomialKoszul f t`.
-- source:
--   Lovitz, Explicit tensors beyond the linear flattening barrier, STOC 2027 submission #694, proof of Lemma 3.4, p.10 (block upper triangular submatrix K with diagonal blocks M_f(2^j)), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/694.pdf

import Mathlib
import Definitions.hex_3c.hex_53.Def_ExplicitTensorBarrier694_Explicit_Construction
import Definitions.hex_c6.hex_62.Def_ExplicitTensorBarrier694_Explicit_PolynomialFamily

namespace ExplicitTensorBarrier694.Explicit.L34

open ExplicitTensorBarrier694.Explicit

/-- Lovitz #694, proof of Lemma 3.4, p.10: the Koszul matrix of S = T_{e,m}|_{span φ} contains a
block upper triangular submatrix whose diagonal blocks are M_f(2^j), 0 ≤ j < me − i. -/
theorem block_rank (e m : ℕ) (he : 2 ≤ e) (i : ℕ) (hi : i < m)
    (φ : Fin (2 * e - 1) → Fin (m * e ^ 2) → ℂ)
    (hφ : ∀ (l : Fin (2 * e - 1)) (a : Fin (m * e ^ 2)), i < a.val / e ^ 2 → φ l a = 0) :
    (∑ j ∈ Finset.range (m * e - i),
        (polynomialKoszul (fun l => ∑ a : Fin (m * e ^ 2),
          if a.val / e ^ 2 = i then
            Polynomial.C (φ l a) * Polynomial.X ^ (a.val % e ^ 2) else 0)
          ((2 : ℂ) ^ j)).rank) ≤
      (koszul (e - 1) (fun l b c => ∑ a, φ l a * blockTensor e m a b c :
        Tensor (2 * e - 1) (m * e ^ 2) (m * e ^ 2))).rank := by sorry

end ExplicitTensorBarrier694.Explicit.L34
