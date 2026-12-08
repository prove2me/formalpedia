-- Prove2me | Theorems.hex_22.hex_ea.Thm_QCapStrongConverse_lemma_10
-- name    : QCapStrongConverse.lemma_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:08:57.193824+00:00
-- url     : https://prove2.me/theorems/22eaf346-ef8f-5c35-b724-162906cdffbc
-- title:
--   Lemma 10 — $s\,C^{(1)}_{1/(1-s)}(\{\omega^x_B\})$ is $\log\dim B$-Lipschitz with a.e. derivative $I(X:B)_\xi$
-- statement:
--   In the setting of Lemma 9 (a fixed finite family of pure $\omega^x_{BE}$), the function $g(s)=s\,C^{(1)}_{1/(1-s)}(\{\omega^x_B\}_x)$, extended by $g(0)=0$, is Lipschitz on $[0,1)$ with constant $\log\dim B$. At every differentiability point $s\in(0,1)$ and for any saddle pair of Lemma 9 at $s$,
--   $$\frac{d}{ds}\big[sC^{(1)}_{1/(1-s)}(\{\omega^x_B\}_x)\big]=I(X:B)_\xi.\qquad(65)$$
--
--   Differences from the source:
--   - encoding: 'for any saddle pair in Lemma 9' → for all saddle data $(p^\star,\sigma^\star,\{\tau^{x,\star}\})$ at $s$ (`IsSaddleData`); reason: $\xi$ is built from the saddle pair and the maximizers of (54), which are unique (58)
--   - encoding: Lipschitz constant $\log\dim B$ → `Real.toNNReal (Real.logb 2 (card B))`; reason: the constant is nonnegative
-- source:
--   Hao-Chung Cheng and Marco Tomamichel, No information transmission through quantum channels above capacity, arXiv:2609.08998v1, Lemma 10, p. 13, Eq. (65)

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic
import Definitions.hex_17.hex_f2.Def_QCapStrongConverse_Tilted

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace QCapStrongConverse

/-- **Lemma 10 (Derivative as Holevo information).** arXiv:2609.08998v1, Lemma 10, p. 13,
Eq. (65). In the setting of Lemma 9 (a fixed family of pure `ω^x_BE`, `x ∈ Fin k`, `k ≥ 1`), the
function `g(s) = s C^{(1)}_{1/(1−s)}({ω^x_B}_x)` on `(0, 1)`, extended by `g(0) = 0`, is Lipschitz
on `[0, 1)` with constant `log₂ dim B`; at every point `s ∈ (0, 1)` where `g` is differentiable and
for every saddle pair of Lemma 9 at `s` (with its maximizers `τ^{x,⋆}`),
`g′(s) = I(X : B)_ξ` (65). -/
theorem lemma_10 {B E : Type*} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {k : ℕ} (hk : 0 < k) (φ : Fin k → (B × E → ℂ)) (hφ : ∀ x, IsUnitVec (φ x)) :
    let g : ℝ → ℝ := fun s => if s = 0 then 0 else s * famRenyiHolevo (1 / (1 - s)) φ
    LipschitzOnWith (Real.toNNReal (Real.logb 2 (Fintype.card B))) g (Set.Ico 0 1) ∧
    ∀ s ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ g s →
      ∀ (p : Fin k → ℝ) (σ : Matrix B B ℂ) (τ : Fin k → Matrix E E ℂ),
        IsSaddleData φ s p σ τ → deriv g s = mutualInfo (xiXB φ s p σ τ) := by sorry

end QCapStrongConverse
