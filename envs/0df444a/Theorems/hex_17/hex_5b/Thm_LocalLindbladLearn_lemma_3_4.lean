-- Prove2me | Theorems.hex_17.hex_5b.Thm_LocalLindbladLearn_lemma_3_4
-- name    : LocalLindbladLearn.lemma_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:19.275588+00:00
-- url     : https://prove2.me/theorems/175b67a4-b9ee-5aab-8c15-0a44e5fb2d0a
-- title:
--   Second moment and variance of the PTM estimator
-- statement:
--   Let $\mathcal L$ be a $k$-local Lindbladian on $n$ qubits. For one shadow experiment at evolution time $t\ge0$ and every $(v,w)\in\mathcal T_k$, the single-shot estimator $\hat R_{vw}$ of Eq. (8) satisfies
--   $$\mathbb E\big[\hat R_{vw}^2\big]=3^{\mathrm{wt}(v)+\mathrm{wt}(w)},\qquad \operatorname{Var}\big[\hat R_{vw}\big]\le3^{\mathrm{wt}(v)+\mathrm{wt}(w)}.$$
--
--   These moments feed the Bernstein bound in Theorem 3.7.
--
--   Differences from the source:
--   - encoding: the $m$-th of $N$ i.i.d. records, $m\in[N]$ → the law of one record at time $t$; reason: the records are independent and identically distributed at a given node, so $m$ does not enter
--   - encoding: PTM entries $R_{vw}(t)$, $L_{vw}$ (real) → real parts of $2^{-n}\operatorname{tr}(\cdot)$; reason: the traces are real for a Lindbladian; same values
-- source:
--   Arad, Chen, Guo, Rebentrost, Yu, Near-Optimal Learning of Local Lindbladians, arXiv:2606.20535v3, Lemma 3.4, p. 23 (PDF 25)

import Mathlib
import Definitions.hex_dc.hex_ef.Def_LocalLindbladLearn_PTM
import Definitions.hex_63.hex_d7.Def_LocalLindbladLearn_Shadow
import Definitions.hex_8d.hex_70.Def_ArbLindbladLearn_IsLindbladCoeffs
import Definitions.hex_6d.hex_8b.Def_ArbLindbladLearn_Supplement_IsKLocal

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal
open LindbladTolerant.Testing ArbLindbladLearn ArbLindbladLearn.Supplement

namespace LocalLindbladLearn

/-- Lemma 3.4 (Variance of the PTM estimator, p. 23, PDF 25), arXiv:2606.20535v3: under the law of one
shadow record at evolution time `t ≥ 0`, `E[R̂_vw²] = 3^{wt(v)+wt(w)}` and
`Var[R̂_vw] ≤ 3^{wt(v)+wt(w)}` for every `(v, w) ∈ 𝒯_k`. -/
theorem lemma_3_4 {n : ℕ} (k : ℕ) (c : Coeffs n) (hc : IsLindbladCoeffs c)
    (hloc : IsKLocal k c) (v w : Pauli n) (hvw : (v, w) ∈ Tk n k) (t : ℝ) (ht : 0 ≤ t) :
    shadowExpect (gen c) t (fun r => Rhat v w r ^ 2) = (3 : ℝ) ^ (weight v + weight w) ∧
      shadowExpect (gen c) t (fun r => (Rhat v w r - shadowExpect (gen c) t (Rhat v w)) ^ 2) ≤
        (3 : ℝ) ^ (weight v + weight w) := by sorry

end LocalLindbladLearn
