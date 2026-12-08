-- Prove2me | Theorems.hex_10.hex_23.Thm_LatticeTrotter_lemma_3
-- name    : LatticeTrotter.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:46.045185+00:00
-- url     : https://prove2.me/theorems/1023f44f-29be-5247-8194-f799a3901d83
-- title:
--   Lemma 3: $\mathscr T_{j+1}(t)=-i\sum_{k=0}^j\binom jkH^{(k)}(t)\mathscr T_{j-k}(t)$
-- statement:
--   Let $H(t)$ be an infinitely differentiable operator-valued function and let $\mathscr T_0=I$, $\mathscr T_j(t)=\mathscr T_{j-1}(t)(-iH(t))+\frac{d}{dt}\mathscr T_{j-1}(t)$ (Eq. (62)). Then for all $j\in\mathbb N$ and all real $t$,
--   $$\mathscr T_{j+1}(t)=-i\sum_{k=0}^j\binom jkH^{(k)}(t)\mathscr T_{j-k}(t).$$
--
--   Differences from the source:
--   - generalization: H(t) a time-dependent Hamiltonian (Hermitian), infinitely differentiable → H : ℝ → Matrix ι ι ℂ infinitely differentiable, not necessarily Hermitian; reason: the recursion and the identity are algebraic in H and its derivatives; Hermitian H is a special case
--   - encoding: operators on a finite-dimensional Hilbert space; ‖·‖ the spectral norm → Matrix ι ι ℂ over a finite index type ι; ‖·‖ the ℓ² operator norm (scoped Matrix.Norms.L2Operator instances); derivatives and integrals in this normed space; reason: every operator of the paper is a finite matrix in a basis; the ℓ² operator norm is the spectral norm
-- source:
--   arXiv:1901.00564v2, Lemma 3, Supplementary Material p. S10 (PDF 17)

import Mathlib
import Definitions.hex_f4.hex_47.Def_LatticeTrotter_Basic
import Definitions.hex_df.hex_eb.Def_LatticeTrotter_TimeDependent

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace LatticeTrotter

/-- Lemma 3 (recursive formula for `T_j`; arXiv:1901.00564v2, Supplementary Material p. S10,
PDF 17), Eq. (63): for the `T_j` of Eq. (62) (`T_0 = I`, `T_j = T_{j−1}(−iH) + T_{j−1}'`) and
every `j ∈ ℕ`, `T_{j+1}(t) = −i Σ_{k=0}^{j} (j choose k) H^{(k)}(t) T_{j−k}(t)`. -/
theorem lemma_3 {ι : Type} [Fintype ι] [DecidableEq ι] (H : ℝ → Matrix ι ι ℂ)
    (hH : ContDiff ℝ ∞ H) (j : ℕ) (t : ℝ) :
    Tj H (j + 1) t =
      -(Complex.I) • ∑ k ∈ Finset.range (j + 1),
        ((j.choose k : ℕ) : ℂ) • (iteratedDeriv k H t * Tj H (j - k) t) := by sorry

end LatticeTrotter
