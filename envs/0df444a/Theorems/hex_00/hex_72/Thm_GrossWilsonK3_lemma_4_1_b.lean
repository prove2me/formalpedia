-- Prove2me | Theorems.hex_00.hex_72.Thm_GrossWilsonK3_lemma_4_1_b
-- name    : GrossWilsonK3.lemma_4_1_b
-- status  : Open
-- author  : @sideart314
-- created : 2026-11-29T15:23:01.972762+00:00
-- url     : https://prove2.me/theorems/00720597-875f-5e5f-b1d8-518432f37e46
-- title:
--   Lemma 4.1: Hölder estimate for the $i\partial\bar\partial$-potential
-- statement:
--   In the setting of Lemma 4.1, let $U_{r_1,r_2}=\{y\in U: r_1<|y|<r_2\}$. If $r_1<r_1'<r_2'<r_2$ and $\overline{U}_{r_1,r_2}\subseteq U^*$, then there is a constant $C$, depending only on $r_1,r_2,r_1',r_2'$ and the periods of $f$ over $U_{r_1,r_2}$, such that whenever $\omega$ satisfies the conditions of Lemma 4.1, the potential $\varphi$ can be chosen with
--   $$\|\varphi\|'_{C^{k+2,\alpha}}\le C\big(\|\alpha\|_{C^{k,\alpha}}+\|\beta\|_{C^{k,\alpha}}+\|\gamma\|_{C^{k,\alpha}}\big).$$
--   Here $C^{k,\alpha}$ norms of functions on $f^{-1}(U_{r_1,r_2})$ are computed as functions on $T^*_{U_{r_1,r_2}}\subset\mathbb{C}^2$, in the coordinates $x,y$, on a bounded open set containing a fundamental domain of each fibre. $\|\cdot\|'$ is the similar norm over $U_{r_1',r_2'}$.
--
--   The estimate controls the gluing correction uniformly in $\epsilon$. It feeds into Theorem 4.4 and the $C^{2,\alpha}$ estimate of Lemma 5.4.
--
--   **Formalization Note** The Hölder exponent is written $\mu$ (the paper reuses $\alpha$ for both the exponent and a coefficient). The bounded open sets $T$ (over $U_{r_1,r_2}$) and $T'$ (over $U_{r_1',r_2'}$) are arbitrary but fixed before $C$, matching the paper's remark that any two such choices give equivalent norms. $k\ge0$ and $0<\mu<1$ are arbitrary.
-- source:
--   M. Gross and P.M.H. Wilson, Large complex structure limits of K3 surfaces, J. Differential Geom. 55 (2000), 475-546, arXiv:math/0008018 (v3, April 2001), https://arxiv.org/abs/math/0008018; §4, Lemma 4.1, second assertion (pp. 35-36)

import Mathlib
import Definitions.hex_ea.hex_89.Def_GrossWilsonK3_CanonicalCoords

open scoped ContDiff ENNReal

namespace GrossWilsonK3

theorem lemma_4_1_b (U : Set ℂ) (τ₁ τ₂ : ℂ → ℂ) (hU : IsI1PeriodData U τ₁ τ₂)
    (r₁ r₁' r₂' r₂ : ℝ) (h₀ : 0 < r₁) (h₁ : r₁ < r₁') (h₂ : r₁' < r₂') (h₃ : r₂' < r₂)
    (hann : {y : ℂ | r₁ ≤ ‖y‖ ∧ ‖y‖ ≤ r₂} ⊆ U \ {0})
    (k : ℕ) (μ : ℝ) (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (T T' : Set C2) (hT : IsOpen T) (hTb : Bornology.IsBounded T)
    (hTf : ContainsFundamentalDomains τ₁ τ₂ T (annulusC r₁ r₂))
    (hT' : IsOpen T') (hT'b : Bornology.IsBounded T')
    (hT'f : ContainsFundamentalDomains τ₁ τ₂ T' (annulusC r₁' r₂')) :
    ∃ C : ℝ, ∀ (α γ : C2 → ℝ) (β : C2 → ℂ),
      ContDiffOn ℝ ∞ α (puncturedTube U) → ContDiffOn ℝ ∞ β (puncturedTube U) →
      ContDiffOn ℝ ∞ γ (puncturedTube U) →
      IsLatticePeriodic U τ₁ τ₂ α → IsLatticePeriodic U τ₁ τ₂ β → IsLatticePeriodic U τ₁ τ₂ γ →
      IsClosed11 U (frameCoeff τ₁ τ₂ α γ β) →
      IsExactOnQuotient U τ₁ τ₂ (frameCoeff τ₁ τ₂ α γ β) →
      (∀ y ∈ U \ {0}, fibreIntegralC τ₁ τ₂ β y = 0) →
      ∃ φ : C2 → ℝ, ContDiffOn ℝ ∞ φ (puncturedTube U) ∧ IsLatticePeriodic U τ₁ τ₂ φ ∧
        IsDdbarOf U (frameCoeff τ₁ τ₂ α γ β) φ ∧
        holderNorm (k + 2) μ φ T' ≤
          ENNReal.ofReal C * (holderNorm k μ α T + holderNorm k μ β T + holderNorm k μ γ T) := by
  sorry

end GrossWilsonK3
