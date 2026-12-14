-- Prove2me | Theorems.hex_1f.hex_bc.Thm_LocalLindbladLearn_lemma_3_3
-- name    : LocalLindbladLearn.lemma_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:08.019886+00:00
-- url     : https://prove2.me/theorems/1fbc8d1c-fedd-5524-ab55-8eec1b6c7c7c
-- title:
--   Unbiased single-shot PTM estimator $\mathbb E[\hat R_{vw}]=R_{vw}(t)$
-- statement:
--   Let $\mathcal L$ be a $k$-local Lindbladian on $n$ qubits. For one shadow experiment at evolution time $t\ge0$ (uniform product Pauli-eigenstate input, $e^{t\mathcal L}$, uniform random Pauli-basis measurement of every qubit), the single-shot estimator $\hat R_{vw}=3^{\mathrm{wt}(w)}\operatorname{tr}(P_w\rho_{\mathrm{in}})\prod_{i\in\mathrm{supp}(v)}3o_i\mathbf 1[B_i=(P_v)_i]$ of Eq. (8) satisfies, for every $(v,w)\in\mathcal T_k$,
--   $$\mathbb E[\hat R_{vw}]=R_{vw}(t).$$
--
--   Differences from the source:
--   - encoding: the $m$-th of $N$ i.i.d. records, $m\in[N]$ → the law of one record at time $t$; reason: the records are independent and identically distributed at a given node, so $m$ does not enter
--   - encoding: PTM entries $R_{vw}(t)$, $L_{vw}$ (real) → real parts of $2^{-n}\operatorname{tr}(\cdot)$; reason: the traces are real for a Lindbladian; same values
-- source:
--   Arad, Chen, Guo, Rebentrost, Yu, Near-Optimal Learning of Local Lindbladians, arXiv:2606.20535v3, Lemma 3.3, p. 21 (PDF 23)

import Mathlib
import Definitions.hex_dc.hex_ef.Def_LocalLindbladLearn_PTM
import Definitions.hex_63.hex_d7.Def_LocalLindbladLearn_Shadow
import Definitions.hex_8d.hex_70.Def_ArbLindbladLearn_IsLindbladCoeffs
import Definitions.hex_6d.hex_8b.Def_ArbLindbladLearn_Supplement_IsKLocal

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal
open LindbladTolerant.Testing ArbLindbladLearn ArbLindbladLearn.Supplement

namespace LocalLindbladLearn

/-- Lemma 3.3 (Unbiased estimator of PTM, p. 21, PDF 23), arXiv:2606.20535v3: under the law of one
shadow record at evolution time `t ≥ 0`, `E[R̂_vw] = R_vw(t)` for every `(v, w) ∈ 𝒯_k`. -/
theorem lemma_3_3 {n : ℕ} (k : ℕ) (c : Coeffs n) (hc : IsLindbladCoeffs c)
    (hloc : IsKLocal k c) (v w : Pauli n) (hvw : (v, w) ∈ Tk n k) (t : ℝ) (ht : 0 ≤ t) :
    shadowExpect (gen c) t (Rhat v w) = ptmR c t v w := by sorry

end LocalLindbladLearn
