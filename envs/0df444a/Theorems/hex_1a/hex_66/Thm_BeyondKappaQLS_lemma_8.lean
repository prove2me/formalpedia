-- Prove2me | Theorems.hex_1a.hex_66.Thm_BeyondKappaQLS_lemma_8
-- name    : BeyondKappaQLS.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:45.064875+00:00
-- url     : https://prove2.me/theorems/1a664536-c48f-5362-acbf-45843907ebf8
-- title:
--   Lemma 8 (constrained orthogonal decomposition induced by two projections)
-- statement:
--   Let $\Pi_0,\Pi_1$ be orthogonal projections on the same finite-dimensional complex inner product space $H$. Then:
--   - (94) $H=\mathrm{Ker}(\Pi_1\Pi_0)\oplus\mathrm{Im}(\Pi_0\Pi_1)$ and $\mathrm{Im}(\Pi_0)=(\mathrm{Im}(\Pi_0)\cap\mathrm{Ker}(\Pi_1))\oplus(\mathrm{Im}(\Pi_0)\cap\mathrm{Ker}(\Pi_1))^\perp_{\mathrm{Im}(\Pi_0)}$, both orthogonal direct sums, where $(\cdot)^\perp_{\mathrm{Im}(\Pi_0)}=\mathrm{Im}(\Pi_0)\cap(\cdot)^\perp$;
--   - (95) $\mathrm{Im}(\Pi_0)\cap\mathrm{Ker}(\Pi_1)\subseteq\mathrm{Ker}(\Pi_1\Pi_0)$ and $\mathrm{Im}(\Pi_0\Pi_1)\subseteq(\mathrm{Im}(\Pi_0)\cap\mathrm{Ker}(\Pi_1))^\perp_{\mathrm{Im}(\Pi_0)}$.
--
--   Differences from the source:
--   - reading: the same space H → a finite-dimensional complex inner product space; reason: the paper's spaces are finite-dimensional registers; in infinite dimension Ker(Π₁Π₀)^⊥ is only the closure of Im(Π₀Π₁)
--   - encoding: orthogonal projection → IsStarProjection (Π² = Π, Π† = Π) on E →L[ℂ] E; reason: the same operators
--   - encoding: orthogonal direct sum K ⊕ L = M → IsCompl K L with K ⟂ L (first), K ⊔ L = M with K ⟂ L (second); reason: orthogonality gives K ∩ L = 0, so the sums are direct
-- source:
--   Dalzell, Li and Su, arXiv:2607.07691v2, Lemma 8, p. 30

import Mathlib

set_option autoImplicit false

namespace BeyondKappaQLS

/-- **Lemma 8** (constrained orthogonal decomposition, arXiv:2607.07691v2, p. 30). Let `Π₀`, `Π₁`
be orthogonal projections on the same finite-dimensional complex inner product space `H`. Then
(94) `H = Ker(Π₁Π₀) ⊕ Im(Π₀Π₁)` and
`Im(Π₀) = (Im(Π₀) ∩ Ker(Π₁)) ⊕ (Im(Π₀) ∩ Ker(Π₁))^⊥_{Im(Π₀)}` are orthogonal direct sums, where
`(·)^⊥_{Im(Π₀)} = Im(Π₀) ∩ (·)^⊥`; and (95) `Im(Π₀) ∩ Ker(Π₁) ⊆ Ker(Π₁Π₀)`,
`Im(Π₀Π₁) ⊆ (Im(Π₀) ∩ Ker(Π₁))^⊥_{Im(Π₀)}`. -/
theorem lemma_8 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (P₀ P₁ : E →L[ℂ] E) (h₀ : IsStarProjection P₀) (h₁ : IsStarProjection P₁) :
    let kerP₁P₀ : Submodule ℂ E := LinearMap.ker ((P₁ * P₀ : E →L[ℂ] E) : E →ₗ[ℂ] E)
    let imP₀P₁ : Submodule ℂ E := LinearMap.range ((P₀ * P₁ : E →L[ℂ] E) : E →ₗ[ℂ] E)
    let imP₀ : Submodule ℂ E := LinearMap.range (P₀ : E →ₗ[ℂ] E)
    let kerP₁ : Submodule ℂ E := LinearMap.ker (P₁ : E →ₗ[ℂ] E)
    -- (94), first decomposition: `H = Ker(Π₁Π₀) ⊕ Im(Π₀Π₁)` (orthogonal direct sum)
    (IsCompl kerP₁P₀ imP₀P₁ ∧ kerP₁P₀.IsOrtho imP₀P₁) ∧
    -- (94), second decomposition: `Im(Π₀) = (Im(Π₀) ∩ Ker(Π₁)) ⊕ (Im(Π₀) ∩ Ker(Π₁))^⊥_{Im(Π₀)}`
    ((imP₀ ⊓ kerP₁) ⊔ (imP₀ ⊓ (imP₀ ⊓ kerP₁)ᗮ) = imP₀ ∧
      (imP₀ ⊓ kerP₁).IsOrtho (imP₀ ⊓ (imP₀ ⊓ kerP₁)ᗮ)) ∧
    -- (95)
    imP₀ ⊓ kerP₁ ≤ kerP₁P₀ ∧ imP₀P₁ ≤ imP₀ ⊓ (imP₀ ⊓ kerP₁)ᗮ := by sorry

end BeyondKappaQLS
