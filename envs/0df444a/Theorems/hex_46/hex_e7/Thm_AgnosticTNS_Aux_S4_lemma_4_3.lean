-- Prove2me | Theorems.hex_46.hex_e7.Thm_AgnosticTNS_Aux_S4_lemma_4_3
-- name    : AgnosticTNS.Aux.S4.lemma_4_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:10:43.102641+00:00
-- url     : https://prove2.me/theorems/46e7f37e-c625-52ec-8127-1d63e8a6b176
-- title:
--   Lemma 4.3: approximate top-eigenspace overlap, $\mathrm{tr}[(I-\Pi_W)\tau]\le 2\eta$
-- statement:
--   This is Lemma 4.3 (approximate top-eigenspace overlap), a subnormalised version of the top-eigenspace argument of [LCH25, Lemma B.1].
--
--   Let $\tau$ and $\hat\tau$ be positive semidefinite operators on a finite-dimensional Hilbert space $\mathcal H=\mathbb C^{\alpha}$, let $r\ge 0$ be an integer and $\eta\in\mathbb R$, and suppose that
--   $$
--   \operatorname{rank}(\tau)\le r \qquad\text{and}\qquad \|\tau-\hat\tau\|_1\le\eta .
--   $$
--   Let $W$ be spanned by $\min\{r,\dim\mathcal H\}$ orthonormal eigenvectors of $\hat\tau$ associated with its largest eigenvalues, counted with multiplicity, with an arbitrary choice within a degenerate eigenspace (so $W=\mathcal H$ when $r\ge\dim\mathcal H$), and let $\Pi_W$ be the orthogonal projector onto $W$. Then
--   $$
--   \operatorname{tr}\big[(I-\Pi_W)\tau\big]\le 2\eta .
--   $$
--
--   The lemma says that the leading $r$-dimensional eigenspace of an estimate $\hat\tau$ captures all but $2\eta$ of the weight of a rank-$r$ operator $\tau$ that $\hat\tau$ approximates in trace norm. It is the perturbation statement behind the approximate disentanglers of Corollary 4.4, and it applies verbatim to subnormalised $\tau$.
--
--   **Formalization Note** Operators are complex matrices indexed by a finite type $\alpha$. The trace norm is `WildeQIT.traceNorm`, and "$W$ is spanned by top eigenvectors of $\hat\tau$" is the mission predicate `AgnosticTNS.IsTopSpan τh r W` (with $\min(r,|\alpha|)$ eigenvectors). The projector $\Pi_W$ is any matrix `PW` with `PW * PW = PW`, `PWᴴ = PW` and range $W$. Since the trace is real, the conclusion is stated for its real part.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States, STOC 2027 submission #1106 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1106.pdf), p. 30, Lemma 4.3, Eqs. (4.13)–(4.14)

import Mathlib
import Definitions.hex_96.hex_7a.Def_AgnosticTNS_IsTopSpan
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
open Matrix
open scoped ComplexOrder

namespace AgnosticTNS.Aux.S4
theorem lemma_4_3 {α : Type} [Fintype α] [DecidableEq α] (τ τh : Matrix α α ℂ)
    (hτ : τ.PosSemidef) (hτh : τh.PosSemidef) (r : ℕ) (η : ℝ)
    (hrank : τ.rank ≤ r) (hη : WildeQIT.traceNorm (τ - τh) ≤ η)
    (W : Submodule ℂ (α → ℂ)) (hW : IsTopSpan τh r W)
    (PW : Matrix α α ℂ) (hPW : PW * PW = PW) (hPWh : PWᴴ = PW)
    (hPWW : LinearMap.range PW.mulVecLin = W) :
    ((1 - PW) * τ).trace.re ≤ 2 * η := by sorry
end AgnosticTNS.Aux.S4
