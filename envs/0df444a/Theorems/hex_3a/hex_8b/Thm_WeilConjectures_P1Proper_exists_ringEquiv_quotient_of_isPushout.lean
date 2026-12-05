-- Prove2me | Theorems.hex_3a.hex_8b.Thm_WeilConjectures_P1Proper_exists_ringEquiv_quotient_of_isPushout
-- name    : WeilConjectures.P1Proper.exists_ringEquiv_quotient_of_isPushout
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:35:49.466162+00:00
-- url     : https://prove2.me/theorems/3a8b9ec3-0cec-4e71-a148-4c81b5c661f4
-- title:
--   A pushout along a surjection of commutative rings is a quotient by the extended kernel
-- statement:
--   Let $A\to B$ and $t:A\to T$ be maps of commutative rings with $t$ surjective, and $P$ their pushout, with maps $b:B\to P$, $T\to P$. Then $b$ induces a ring isomorphism $B/(\ker t)B\cong P$.
-- source:
--   Auxiliary lemma of this formalization (standard commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits TensorProduct
set_option backward.isDefEq.respectTransparency.types false
universe u

theorem WeilConjectures.P1Proper.exists_ringEquiv_quotient_of_isPushout {A B T P : CommRingCat.{u}} {a : A ⟶ B}
    {t : A ⟶ T} {b : B ⟶ P} {tb : T ⟶ P} (h : IsPushout a t b tb)
    (ht : Function.Surjective t.hom) :
    ∃ e : (B ⧸ (RingHom.ker t.hom).map a.hom) ≃+* P,
      ∀ x : B, e (Ideal.Quotient.mk _ x) = b x := by sorry
