-- Prove2me | Theorems.hex_39.hex_e5.Thm_WeilConjectures_Etale_HenselPair_exists_etaleLift_of_quotient
-- name    : WeilConjectures.Etale.HenselPair.exists_etaleLift_of_quotient
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:14.626338+00:00
-- url     : https://prove2.me/theorems/39e5bc4d-7650-5481-946e-a18b11038155
-- title:
--   An étale algebra over $A/I$ lifts to an étale algebra over $A$
-- statement:
--   Let $A$ be a ring, $I$ an ideal and $f:A/I\to B$ an étale ring map. There are an étale $A$-algebra $C$ and a surjective ring map $g:C\to B$ with $g\circ(A\to C)=f\circ(A\to A/I)$ and $\ker g=IC$; i.e. $B\cong C/IC$ over $A/I$.
-- source:
--   Lifting étale algebras along a surjection (local structure of étale maps); auxiliary lemma of this formalization, no specific source checked. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open scoped TensorProduct
universe u
variable {A : Type u} [CommRing A]

theorem WeilConjectures.Etale.HenselPair.exists_etaleLift_of_quotient
    (I : Ideal A) {B : Type u} [CommRing B] (f : A ⧸ I →+* B) (hf : f.Etale) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C) (g : C →+* B),
      Algebra.Etale A C ∧ Function.Surjective g ∧
        g.comp (algebraMap A C) = f.comp (Ideal.Quotient.mk I) ∧
        RingHom.ker g = I.map (algebraMap A C) := by sorry
