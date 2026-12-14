-- Prove2me | Theorems.hex_47.hex_de.Thm_BeyondKappaQLS_lemma_10
-- name    : BeyondKappaQLS.lemma_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:22.84216+00:00
-- url     : https://prove2.me/theorems/47de9470-e4b6-5edf-9a5f-dcdf8c2eb9a7
-- title:
--   Lemma 10 (effective gap lemma for $W=(2\Pi_0-I)(I-2\Pi_1)$)
-- statement:
--   Let $\Pi_0,\Pi_1$ be orthogonal projections on the same finite-dimensional complex inner product space and $W=(2\Pi_0-I)(I-2\Pi_1)$. For every phase function $f:\{e^{i\theta}:\theta\in[-\pi,\pi]\}\to[-1,1]$, with $f(W)$ the functional calculus of the unitary $W$:
--   1. $\|f(W)y\|\le\max_{\theta\in[-\pi,\pi]}|f(e^{i\theta})|\,\|y\|$ for every $y$;
--   2. $f(W)y=f(1)y$ for every $y\in\mathrm{Im}(\Pi_0)\cap\mathrm{Ker}(\Pi_1)$;
--   3. $\|f(W)y\|\le\max_{\theta\in[-\pi,\pi]}|f(e^{i\theta})\sin(\theta/2)|\,\|\Pi_1z\|$ for every $y=\Pi_0\Pi_1z\in\mathrm{Im}(\Pi_0\Pi_1)$.
--
--   Differences from the source:
--   - reading: the same space → a finite-dimensional complex inner product space; reason: the paper's setting (finite registers); f(W) is the spectral sum over the finitely many eigenvalues of W
--   - encoding: f : {e^{iθ} | θ ∈ [−π, π]} → [−1, 1] → f : ℂ → ℝ with |f(e^{iθ})| ≤ 1 for every θ; reason: values off the unit circle do not enter f(W), since the spectrum of the unitary W lies on the circle
--   - reading: max_{θ∈[−π,π]} → supremum over θ ∈ [−π, π]; reason: the functions need not be continuous; they are bounded, so the supremum is finite (and equals the max when attained)
--   - encoding: f(W) → Mathlib's continuous functional calculus cfc f W; reason: on a finite spectrum every function is continuous, and cfc is Σ_λ f(λ)P_λ
-- source:
--   Dalzell, Li and Su, arXiv:2607.07691v2, Lemma 10, p. 31

import Mathlib
import Definitions.hex_57.hex_96.Def_BeyondKappaQLS_Dirichlet
import Definitions.hex_d7.hex_28.Def_BeyondKappaQLS_PhaseCalc

set_option autoImplicit false

namespace BeyondKappaQLS

/-- **Lemma 10** (effective gap lemma, arXiv:2607.07691v2, p. 31). Let `Π₀`, `Π₁` be orthogonal
projections on the same finite-dimensional complex inner product space and
`W = (2Π₀ − I)(I − 2Π₁)`. For every phase function `f : {e^{iθ} : θ ∈ [−π, π]} → [−1, 1]`:
1. `‖f(W)y‖ ≤ max_{θ∈[−π,π]} |f(e^{iθ})| ‖y‖` for every `y`;
2. `f(W)y = f(1)y` for every `y ∈ Im(Π₀) ∩ Ker(Π₁)`;
3. `‖f(W)y‖ ≤ max_{θ∈[−π,π]} |f(e^{iθ}) sin(θ/2)| ‖Π₁z‖` for every `y = Π₀Π₁z ∈ Im(Π₀Π₁)`. -/
theorem lemma_10 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (P₀ P₁ : E →L[ℂ] E) (h₀ : IsStarProjection P₀)
    (h₁ : IsStarProjection P₁) (f : ℂ → ℝ)
    (hf : ∀ θ : ℝ, |f (Complex.exp (θ * Complex.I))| ≤ 1) :
    (∀ y : E, ‖phaseApply (fun z => (f z : ℂ)) (walkCLM P₀ P₁) y‖ ≤
      circleSup (fun z => (f z : ℂ)) * ‖y‖) ∧
    (∀ y : E, P₀ y = y → P₁ y = 0 →
      phaseApply (fun z => (f z : ℂ)) (walkCLM P₀ P₁) y = (f 1 : ℂ) • y) ∧
    (∀ z : E, ‖phaseApply (fun z => (f z : ℂ)) (walkCLM P₀ P₁) (P₀ (P₁ z))‖ ≤
      gval (fun z => (f z : ℂ)) * ‖P₁ z‖) := by sorry

end BeyondKappaQLS
