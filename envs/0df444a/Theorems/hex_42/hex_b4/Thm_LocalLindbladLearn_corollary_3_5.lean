-- Prove2me | Theorems.hex_42.hex_b4.Thm_LocalLindbladLearn_corollary_3_5
-- name    : LocalLindbladLearn.corollary_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:32.284657+00:00
-- url     : https://prove2.me/theorems/42b4015e-5947-55b7-bf57-81d3f760cd93
-- title:
--   Bias of the PTM generator estimator $|\mathbb E[\hat L_{vw}]-L_{vw}|\le\varepsilon/2$
-- statement:
--   Let $\mathcal L$ be a $k$-local Lindbladian on $n$ qubits with $\lambda_{\mathrm{loc}}\le\Lambda$, let $0<\varepsilon<k\Lambda$, and set $T=1/(2k\Lambda)$, $q=\lceil\log_2(2k\Lambda/\varepsilon)\rceil$. For any number $N\ge1$ of records per node, the estimator
--   $$\hat L_{vw}=\ell'_0(0)\mathbf 1[v=w]+\sum_{j=1}^q\ell'_j(0)\,\frac1N\sum_{m=1}^N\hat R_{vw}(t_j,m)\qquad\text{(Eq. (9))}$$
--   computed from independent shadow records satisfies, for every $(v,w)\in\mathcal T_k$,
--   $$\big|\mathbb E[\hat L_{vw}]-L_{vw}\big|\le\frac\varepsilon2 .$$
--
--   Differences from the source:
--   - reading: Section 3 standing assumption $\varepsilon<k\Lambda$ (p. 18) → hypothesis `ε < k * Λ`; reason: stated once at the top of Section 3; it makes $q\ge1$
--   - encoding: an $n$-qubit, $k$-local Lindbladian (with $n,k\ge1$ implicit) → hypotheses `1 ≤ n`, `1 ≤ k`; reason: nondegeneracy: excludes only the empty system and the Lindbladian with no terms
--   - encoding: PTM entries $R_{vw}(t)$, $L_{vw}$ (real) → real parts of $2^{-n}\operatorname{tr}(\cdot)$; reason: the traces are real for a Lindbladian; same values
--   - encoding: $N$ records per node (implicitly $N\ge1$) → hypothesis `1 ≤ N`; reason: the average $\frac1N\sum_m$ is defined only for $N\ge1$
-- source:
--   Arad, Chen, Guo, Rebentrost, Yu, Near-Optimal Learning of Local Lindbladians, arXiv:2606.20535v3, Corollary 3.5, p. 24 (PDF 26)

import Mathlib
import Definitions.hex_dc.hex_ef.Def_LocalLindbladLearn_PTM
import Definitions.hex_2a.hex_29.Def_LocalLindbladLearn_Algorithm1
import Definitions.hex_8d.hex_70.Def_ArbLindbladLearn_IsLindbladCoeffs
import Definitions.hex_6d.hex_8b.Def_ArbLindbladLearn_Supplement_IsKLocal
import Definitions.hex_53.hex_d9.Def_ArbLindbladLearn_Supplement_LocalStrengthLE

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal
open LindbladTolerant.Testing ArbLindbladLearn ArbLindbladLearn.Supplement

namespace LocalLindbladLearn

/-- Corollary 3.5 (Bias of the PTM generator estimator, p. 24, PDF 26), arXiv:2606.20535v3: with
`T = 1/(2kΛ)`, `q = ⌈log₂(2kΛ/ε)⌉` and any number `N ≥ 1` of records per node, the estimator
`L̂_vw` of Eq. (9) satisfies `|E[L̂_vw] − L_vw| ≤ ε/2` for every `(v, w) ∈ 𝒯_k`. -/
theorem corollary_3_5 {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk : 1 ≤ k) (Λ ε : ℝ) (hΛ : 0 < Λ)
    (hε : 0 < ε) (hεk : ε < k * Λ) (c : Coeffs n) (hc : IsLindbladCoeffs c)
    (hloc : IsKLocal k c) (hstr : LocalStrengthLE c Λ) (N : ℕ) (hN : 1 ≤ N) (v w : Pauli n)
    (hvw : (v, w) ∈ Tk n k) :
    |alg1Expect (gen c) (alg1q k Λ ε) (alg1T k Λ) N
        (fun D => alg1Estimate (alg1T k Λ) D v w) - ptmL c v w| ≤ ε / 2 := by sorry

end LocalLindbladLearn
