-- Prove2me | Theorems.hex_3d.hex_ba.Thm_QObliqueEig_lemma_1
-- name    : QObliqueEig.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:25.517435+00:00
-- url     : https://prove2.me/theorems/3dba95e1-b983-56d1-93a6-6fdf5019d510
-- title:
--   Lemma 1 — the Riesz projector over an enclosing curve is the oblique projection onto the enclosed generalized eigenspaces
-- statement:
--   Let $A$ be a square matrix, $\mathrm{Spec}_{\rm in}\subseteq\mathrm{Spec}(A)$, and $\gamma$ a closed curve avoiding $\mathrm{Spec}(A)$ with winding number $1$ about every point of $\mathrm{Spec}_{\rm in}$ and $0$ about every point of $\mathrm{Spec}_{\rm out}=\mathrm{Spec}(A)\setminus\mathrm{Spec}_{\rm in}$. Then the Riesz projector $\Pi_{\rm in}=\frac1{2\pi i}\int_\gamma(zI-A)^{-1}dz$ satisfies $\Pi_{\rm in}^2=\Pi_{\rm in}$, $\mathrm{Im}\,\Pi_{\rm in}=\bigoplus_{\lambda\in\mathrm{Spec}_{\rm in}}\mathcal H_\lambda$ and $\mathrm{Ker}\,\Pi_{\rm in}=\bigoplus_{\lambda\in\mathrm{Spec}_{\rm out}}\mathcal H_\lambda$, where $\mathcal H_\lambda$ is the generalized eigenspace of $\lambda$ (32).
--
--   Differences from the source:
--   - generalization: a closed curve C traversed counterclockwise (regularity left implicit, piecewise smooth) → a closed curve γ : [0,1] → ℂ that is Lipschitz on [0,1] (IsLoop); reason: every piecewise C¹ closed curve is Lipschitz, so the statement specializes to the source; Cauchy theory holds for rectifiable curves
--   - reading: C encloses Spec_in(A) and excludes Spec_out(A) → winding number 1 about every point of Spec_in and 0 about every point of Spec_out = Spec(A) \ Spec_in, γ avoiding Spec(A); reason: the proof of Lemma 1 (36) uses exactly these winding numbers ("for k = 0 the integral is the winding number of C about λ")
--   - encoding: ⊕ of generalized eigenspaces H_λ = Ker (A − λI)^{m_λ} → ⨆ of Module.End.maxGenEigenspace (toLin' A) λ; reason: the generalized eigenspaces are independent, so their supremum is their direct sum
-- source:
--   arXiv:2609.40254v1, Lemma 1, p. 19

import Mathlib
import Definitions.hex_78.hex_9d.Def_QObliqueEig_Core

set_option autoImplicit false

open scoped Matrix

namespace QObliqueEig

/-- **Lemma 1** (arXiv:2609.40254v1, p. 19). Let `A` be a square matrix, `Spec_in ⊆ Spec(A)`,
and `γ` a closed (Lipschitz, e.g. piecewise `C¹`) curve avoiding `Spec(A)` that encloses
`Spec_in` (winding number `1` about each of its points) and excludes `Spec_out = Spec(A) \ Spec_in`
(winding number `0`). Then the Riesz projector `Π_in = (1/2πi)∮_γ (zI − A)⁻¹ dz` (33) satisfies
(34): (i) `Π_in² = Π_in`; (ii) `Im Π_in = ⊕_{λ ∈ Spec_in} H_λ`; (iii) `Ker Π_in = ⊕_{λ ∈ Spec_out} H_λ`,
where `H_λ = Ker (A − λI)^{m_λ}` is the generalized eigenspace (32). -/
theorem lemma_1 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (Sin : Set ℂ)
    (hSin : Sin ⊆ spectrum ℂ A) (γ : ℝ → ℂ) (hγ : IsLoop γ)
    (havoid : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ spectrum ℂ A)
    (hin : ∀ μ ∈ Sin, windingNumber γ μ = 1)
    (hout : ∀ μ ∈ spectrum ℂ A \ Sin, windingNumber γ μ = 0) :
    rieszCurve γ A * rieszCurve γ A = rieszCurve γ A ∧
      LinearMap.range (Matrix.toLin' (rieszCurve γ A)) =
        ⨆ μ ∈ Sin, Module.End.maxGenEigenspace (Matrix.toLin' A) μ ∧
      LinearMap.ker (Matrix.toLin' (rieszCurve γ A)) =
        ⨆ μ ∈ spectrum ℂ A \ Sin, Module.End.maxGenEigenspace (Matrix.toLin' A) μ := by sorry

end QObliqueEig
