-- Prove2me | Theorems.hex_3a.hex_c8.Thm_WeilConjectures_HigherDirectImage_Curve_mem_closure_pullback_sections
-- name    : WeilConjectures.HigherDirectImage.Curve.mem_closure_pullback_sections
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:00:04.718229+00:00
-- url     : https://prove2.me/theorems/3ac83c15-f1e6-5b65-be26-d6781cd35b5e
-- title:
--   Sections of a fibre product of affine opens
-- statement:
--   Let $P=X\times_RY$ with projections $p_1,p_2$, and $U\subseteq X$, $V\subseteq Y$ affine opens. Then $p_1^{-1}U\cap p_2^{-1}V$ is affine and every section over it is a finite sum of products $p_1^*a\cdot p_2^*b$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing TensorProduct
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.HigherDirectImage.Curve.mem_closure_pullback_sections {R : Type} [CommRing R] {X Y P : Scheme.{0}}
    {fX : X ⟶ Spec (.of R)} {fY : Y ⟶ Spec (.of R)} {p₁ : P ⟶ X} {p₂ : P ⟶ Y}
    (hP : IsPullback p₁ p₂ fX fY) {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens}
    (hV : IsAffineOpen V) :
    IsAffineOpen (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V) ∧ ∀ s : Γ(P, p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V),
      s ∈ AddSubmonoid.closure {x | ∃ a b, x = p₁.appLE U _ inf_le_left a *
        p₂.appLE V _ inf_le_right b} := by sorry
