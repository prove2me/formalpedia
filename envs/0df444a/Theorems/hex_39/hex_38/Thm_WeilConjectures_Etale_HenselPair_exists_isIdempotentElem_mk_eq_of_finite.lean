-- Prove2me | Theorems.hex_39.hex_38.Thm_WeilConjectures_Etale_HenselPair_exists_isIdempotentElem_mk_eq_of_finite
-- name    : WeilConjectures.Etale.HenselPair.exists_isIdempotentElem_mk_eq_of_finite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:25.79368+00:00
-- url     : https://prove2.me/theorems/3938de8c-6356-5614-8230-190c94699525
-- title:
--   Idempotents lift along quotients of a finite algebra over a henselian local ring
-- statement:
--   Let $A$ be a henselian local ring, $C$ a finite $A$-algebra and $J$ an ideal of $C$. Every idempotent of $C/J$ is the image of an idempotent of $C$.
-- source:
--   Standard (finite algebras over henselian local rings); as cited in the source file; not checked in the PDF in this pass. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open Polynomial IsLocalRing TensorProduct
universe u v

theorem WeilConjectures.Etale.HenselPair.exists_isIdempotentElem_mk_eq_of_finite {A : Type u} [CommRing A]
    [HenselianLocalRing A] {C : Type v} [CommRing C] [Algebra A C] [Module.Finite A C]
    (J : Ideal C) {ē : C ⧸ J} (hē : IsIdempotentElem ē) :
    ∃ e : C, IsIdempotentElem e ∧ Ideal.Quotient.mk J e = ē := by sorry
