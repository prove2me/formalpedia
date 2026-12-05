-- Prove2me | Theorems.hex_22.hex_7b.Thm_RingHom_Etale_quotient_span_sub_of_etale_eval2Hom
-- name    : RingHom.Etale.quotient_span_sub_of_etale_eval2Hom
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:31.835005+00:00
-- url     : https://prove2.me/theorems/227be14a-2d7b-50fc-b84c-148165497b04
-- title:
--   Fixing étale coordinates at a rational value gives an étale algebra
-- statement:
--   Let $\varphi:A\to B$ and $t_1,\dots,t_d\in B$ with $A[x_1,\dots,x_d]\to B$, $x_i\mapsto t_i$, étale, and $a_1,\dots,a_d\in A$. Then $A\to B/(t_i-\varphi(a_i))_i$ is étale.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 37.4 (tag 02GO): base change of étale morphisms, p. 79. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u
open TensorProduct

theorem RingHom.Etale.quotient_span_sub_of_etale_eval2Hom {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) {d : ℕ} (t : Fin d → B) (ht : (MvPolynomial.eval₂Hom φ t).Etale) (a : Fin d → A) :
    ((Ideal.Quotient.mk (Ideal.span (Set.range fun i => t i - φ (a i)))).comp φ).Etale := by sorry
