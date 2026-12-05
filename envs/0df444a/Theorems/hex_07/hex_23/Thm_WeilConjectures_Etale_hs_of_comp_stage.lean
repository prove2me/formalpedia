-- Prove2me | Theorems.hex_07.hex_23.Thm_WeilConjectures_Etale_hs_of_comp_stage
-- name    : WeilConjectures.Etale.hs_of_comp_stage
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:13.759195+00:00
-- url     : https://prove2.me/theorems/072345af-5104-5d8d-b462-b33d06427d85
-- title:
--   Algebraicity over B implies algebraicity over an intermediate ring
-- statement:
--   Let $\varphi:B\to C$, $\psi:C\to O$ and $t:\operatorname{Spec}\Omega\to\operatorname{Spec}O$ with $\Omega$ a field. If every element of $\Omega$ is a root of a nonzero polynomial with coefficients in the image of $B$ (through $\psi\circ\varphi$ and $t$), then every element of $\Omega$ is a root of a nonzero polynomial with coefficients in the image of $C$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry

theorem WeilConjectures.Etale.hs_of_comp_stage {B C O : Type} [CommRing B] [CommRing C] [CommRing O]
    (φ : B →+* C) (ψ : C →+* O) {Ω : Type} [Field Ω] (t : Spec (.of Ω) ⟶ Spec (.of O))
    (hs : ∀ y : Ω, ∃ p : Polynomial B,
      p.map (Spec.preimage (t ≫ Spec.map (CommRingCat.ofHom (ψ.comp φ)))).hom ≠ 0 ∧
        (p.map (Spec.preimage (t ≫ Spec.map (CommRingCat.ofHom (ψ.comp φ)))).hom).eval y = 0) :
    ∀ y : Ω, ∃ p : Polynomial C,
      p.map (Spec.preimage (t ≫ Spec.map (CommRingCat.ofHom ψ))).hom ≠ 0 ∧
        (p.map (Spec.preimage (t ≫ Spec.map (CommRingCat.ofHom ψ))).hom).eval y = 0 := by sorry
