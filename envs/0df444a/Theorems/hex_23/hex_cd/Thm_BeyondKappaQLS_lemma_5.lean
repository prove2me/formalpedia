-- Prove2me | Theorems.hex_23.hex_cd.Thm_BeyondKappaQLS_lemma_5
-- name    : BeyondKappaQLS.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:54.434424+00:00
-- url     : https://prove2.me/theorems/23cdff24-3970-58e5-95f0-bdd17e2024f5
-- title:
--   Lemma 5 (the Palais matrix: factorization, rotation, unitarity, determinant one and uniqueness)
-- statement:
--   Let $|b_0\rangle,|b_1\rangle\in\mathbb C^n$ be linearly independent unit vectors with $\langle b_0|b_1\rangle\in\mathbb R$, and $|w\rangle=(|b_0\rangle+|b_1\rangle)/\||b_0\rangle+|b_1\rangle\|$. The Palais matrix $V=I-2|w\rangle\langle w|+2|b_1\rangle\langle b_0|$ satisfies
--   - (73) $V=(I-2|w\rangle\langle w|)(I-2|b_0\rangle\langle b_0|)$;
--   - 1. $V|b_0\rangle=|b_1\rangle$, and $V$ is the identity on $\mathrm{Span}^\perp(|b_0\rangle,|b_1\rangle)$;
--   - 2. $VV^\dagger=V^\dagger V=I$ and $\det V=+1$.
--
--   Conversely, every matrix with properties 1 and 2 equals $V$.
--
--   Differences from the source:
--   - encoding: unit vectors and matrices on a finite-dimensional complex space → vectors ι → ℂ and matrices Matrix ι ι ℂ for an arbitrary finite index type ι; ⟨b₀|b₁⟩ = star b₀ ⬝ᵥ b₁; reason: every finite-dimensional complex inner product space is unitarily ℂ^ι
--   - encoding: V restricted to Span⊥(|b₀⟩,|b₁⟩) = I → V v = v for every v with ⟨b₀|v⟩ = ⟨b₁|v⟩ = 0; reason: the same subspace
--   - encoding: VV† = V†V = I → V ∈ Matrix.unitaryGroup; reason: the same condition
-- source:
--   Dalzell, Li and Su, arXiv:2607.07691v2, Lemma 5, p. 24

import Mathlib
import Definitions.hex_e0.hex_7b.Def_BeyondKappaQLS_Palais

set_option autoImplicit false

open Matrix

namespace BeyondKappaQLS

/-- **Lemma 5** (Palais matrix, arXiv:2607.07691v2, p. 24). Let `|b₀⟩`, `|b₁⟩` be linearly
independent unit vectors with `⟨b₀|b₁⟩ ∈ ℝ` and `|w⟩ = (|b₀⟩ + |b₁⟩)/‖|b₀⟩ + |b₁⟩‖`. The Palais
matrix `V = I − 2|w⟩⟨w| + 2|b₁⟩⟨b₀|` satisfies (73) `V = (I − 2|w⟩⟨w|)(I − 2|b₀⟩⟨b₀|)`;
1. `V|b₀⟩ = |b₁⟩` and `V` is the identity on `Span⊥(|b₀⟩, |b₁⟩)`;
2. `VV† = V†V = I` and `det V = +1`;
and conversely every matrix with properties 1 and 2 equals `V`. -/
theorem lemma_5 {ι : Type*} [Fintype ι] [DecidableEq ι] (b₀ b₁ : ι → ℂ)
    (h₀ : vnorm b₀ = 1) (h₁ : vnorm b₁ = 1) (hli : LinearIndependent ℂ ![b₀, b₁])
    (hreal : (star b₀ ⬝ᵥ b₁).im = 0) :
    palais b₀ b₁ = (1 - (2 : ℂ) • ketBra (normalize (b₀ + b₁)) (normalize (b₀ + b₁))) *
      (1 - (2 : ℂ) • ketBra b₀ b₀) ∧
    palais b₀ b₁ *ᵥ b₀ = b₁ ∧
    (∀ v : ι → ℂ, star b₀ ⬝ᵥ v = 0 → star b₁ ⬝ᵥ v = 0 → palais b₀ b₁ *ᵥ v = v) ∧
    palais b₀ b₁ ∈ unitaryGroup ι ℂ ∧ (palais b₀ b₁).det = 1 ∧
    ∀ V : Matrix ι ι ℂ, V *ᵥ b₀ = b₁ →
      (∀ v : ι → ℂ, star b₀ ⬝ᵥ v = 0 → star b₁ ⬝ᵥ v = 0 → V *ᵥ v = v) →
      V ∈ unitaryGroup ι ℂ → V.det = 1 → V = palais b₀ b₁ := by sorry

end BeyondKappaQLS
